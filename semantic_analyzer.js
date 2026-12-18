/* Guided semantic-analysis lab: unambiguous arithmetic grammar, SDD, parse tree and annotations. */
(() => {
  const byId = id => document.getElementById(id);
  const escText = value => String(value).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
  let result = null, unlocked = 0;
  const grammar = [
    'Program → Stmt*',
    'Stmt   → TYPE ID = Expr ; | Expr ;',
    'Expr   → Expr + Term | Expr - Term | Term',
    'Term   → Term * Factor | Term / Factor | Term % Factor | Factor',
    'Factor → ( Expr ) | NUMBER | ID',
    'TYPE   → int | float | disease'
  ];
  const sdd = [
    ['Production','Semantic rule'],
    ['Program → Stmt*','Program.symbols = statements evaluated in source order; Program.value = last Stmt.value'],
    ['Expr → Term','Expr.type = Term.type; Expr.value = Term.value'],
    ['Expr → Expr₁ + Term','Expr.type = promote(Expr₁.type, Term.type); Expr.value = Expr₁.value + Term.value'],
    ['Expr → Expr₁ − Term','Expr.type = promote(Expr₁.type, Term.type); Expr.value = Expr₁.value − Term.value'],
    ['Term → Factor','Term.type = Factor.type; Term.value = Factor.value'],
    ['Term → Term₁ op Factor','Term.type = promote(Term₁.type, Factor.type); Term.value = Term₁.value op Factor.value'],
    ['Factor → NUMBER','Factor.type = token type; Factor.value = token value'],
    ['Factor → STRING','Factor.type = string; Factor.value = unquoted token value'],
    ['Factor → ( Expr )','Factor.type = Expr.type; Factor.value = Expr.value'],
    ['Factor → ID','Factor.type/value = symbol table entry (error when undeclared)'],
    ['Stmt → TYPE ID = Expr ;','Check assignable(Expr.type, TYPE); disease accepts a STRING label; record ID with TYPE']
  ];
  function tokens(source) {
    const out=[]; let i=0;
    while(i<source.length){
      if(/\s/.test(source[i])){i++;continue}
      if(source.slice(i,i+2)==='//'){while(i<source.length&&source[i]!=='\n')i++;continue}
      const rest=source.slice(i), m=rest.match(/^("(?:[^"\\]|\\.)*")|^(\d+\.\d+|\d+|[A-Za-z_]\w*|[()+*/%\-;=])/);
      if(!m)throw Error(`Unexpected character “${source[i]}” at column ${i+1}.`);
      const v=m[0];out.push({v,kind:v.startsWith('"')?'string':/^\d/.test(v)?(v.includes('.')?'float':'int'):/^[A-Za-z_]/.test(v)?(/^(int|float|disease)$/.test(v)?'type':'id'):'symbol',pos:i});i+=v.length;
    }
    out.push({v:'$'});return out;
  }
  const node=(name,children=[],value=null)=>({name,children,value,attributes:null});
  function parse(source){
    const ts=tokens(source);let p=0;const peek=()=>ts[p],take=v=>{if(peek().v!==v)throw Error(`Expected “${v}” at column ${(peek().pos||0)+1}, found “${peek().v}”.`);return ts[p++]},leaf=t=>node(t.kind==='id'?'ID':t.kind==='type'?'TYPE':t.kind==='int'||t.kind==='float'?'NUMBER':t.kind.toUpperCase(),[],t.v);
    function takeId(){if(peek().kind!=='id')throw Error(`Expected an identifier at column ${(peek().pos||0)+1}.`);return ts[p++]}
    function factor(){if(peek().v==='('){const l=ts[p++],e=expr(),r=take(')');return node('Factor',[leaf(l),e,leaf(r)])}if(peek().kind==='int'||peek().kind==='float'||peek().kind==='string'){return node('Factor',[leaf(ts[p++])])}if(peek().kind==='id')return node('Factor',[leaf(ts[p++])]);throw Error(`Expected a number, disease label, identifier, or “(” at column ${(peek().pos||0)+1}.`)}
    function term(){let a=factor();while(['*','/','%'].includes(peek().v)){const op=ts[p++],b=factor();a=node('Term',[a,leaf(op),b])}return a}
    function expr(){let a=term();while(['+','-'].includes(peek().v)){const op=ts[p++],b=term();a=node('Expr',[a,leaf(op),b])}return a}
    const statements=[];
    while(peek().v!=='$'){
      let decl=null,children=[];
      if(peek().kind==='type'){const t=ts[p++],id=takeId();decl={type:t.v,name:id.v};take('=');children=[leaf(t),leaf(id),leaf({kind:'symbol',v:'='})]}
      const e=expr();children.push(e);if(peek().v===';'){take(';');children.push(leaf({kind:'symbol',v:';'}))}else throw Error(`Expected “;” before “${peek().v}”.`);
      statements.push(Object.assign(node('Stmt',children),{decl}));
    }
    if(!statements.length)throw Error('Enter at least one arithmetic statement.');
    return {tree:node('Program',statements)};
  }
  function analyze(source){
    const parsed=parse(source),symbols=new Map(),diagnostics=[];
    function synth(n){
      if(n.value!==null){const t=n.name==='NUMBER'?(/\./.test(n.value)?'float':'int'):n.name==='STRING'?'string':null;n.attributes=t?{type:t,value:t==='string'?JSON.parse(n.value):Number(n.value)}:{lexeme:n.value};return n.attributes}
      if(n.name==='Factor'){
        if(n.children.length===3){const a=synth(n.children[1]);n.attributes={...a};return n.attributes}
        const x=n.children[0];if(x.name==='ID'){const entry=symbols.get(x.value);if(!entry){diagnostics.push(`Undeclared identifier “${x.value}”.`);n.attributes={type:'error',value:'—'}}else n.attributes={...entry};x.attributes={...n.attributes};return n.attributes}
        n.attributes={...synth(x)};return n.attributes;
      }
      if(n.name==='Term'||n.name==='Expr'){
        if(n.children.length===1){n.attributes={...synth(n.children[0])};return n.attributes}
        const a=synth(n.children[0]),op=n.children[1].value,b=synth(n.children[2]);let type=a.type==='float'||b.type==='float'?'float':'int',value='—';
        if(a.type==='error'||b.type==='error')type='error';
        else if(!['int','float'].includes(a.type)||!['int','float'].includes(b.type)){diagnostics.push(`Operator “${op}” requires numeric operands, got ${a.type} and ${b.type}.`);type='error'}
        else if(op==='/'&&b.value===0){diagnostics.push('Division by zero.');type='error'}
        else {const f={'+':()=>a.value+b.value,'-':()=>a.value-b.value,'*':()=>a.value*b.value,'/':()=>a.value/b.value,'%':()=>a.value%b.value};value=f[op]();if(type==='int')value=Math.trunc(value);else value=Number(value.toFixed(8))}
        n.attributes={type,value};return n.attributes;
      }
      if(n.name==='Stmt'){
        const e=n.decl?n.children[3]:n.children[0];
        if(!n.decl){n.attributes={...synth(e)};return n.attributes}
        const [ty,id,,]=n.children;const a=synth(e),target=ty.value;
        const compatible=target==='disease'?a.type==='string'||a.type==='disease':target==='float'?a.type==='int'||a.type==='float':target==='int'?a.type==='int':false;
        if(a.type!=='error'&&!compatible)diagnostics.push(`Cannot assign ${a.type} value to ${target} “${id.value}”.`);
        ty.attributes={lexeme:target,type:target};id.attributes={lexeme:id.value,type:target,value:a.value};
        if(symbols.has(id.value))diagnostics.push(`Duplicate declaration of “${id.value}”.`);
        if(a.type!=='error')symbols.set(id.value,{type:target,value:a.value});
        n.attributes={type:target,value:a.value,identifier:id.value};return n.attributes;
      }
      if(n.name==='Program'){let a={};for(const child of n.children)a=synth(child);n.attributes={...a};return n.attributes}
      return n.attributes={};
    }
    const attrs=synth(parsed.tree);return {...parsed,attrs,symbols:[...symbols.entries()],diagnostics};
  }
  function drawTree(root,annotate=false){
    let nextX=0,maxDepth=0;
    function place(n,depth){n.depth=depth;maxDepth=Math.max(maxDepth,depth);if(!n.children.length){n.x=nextX;nextX+=104}else{n.children.forEach(c=>place(c,depth+1));n.x=(n.children[0].x+n.children[n.children.length-1].x)/2}n.y=depth*96+42}
    place(root,0);const width=Math.max(220,nextX+20),height=(maxDepth+1)*96+16,nodes=[];function collect(n){nodes.push(n);n.children.forEach(collect)}collect(root);
    const links=nodes.flatMap(n=>n.children.map(c=>`<line x1="${n.x+31}" y1="${n.y+31}" x2="${c.x+31}" y2="${c.y+31}" stroke="var(--mu)" stroke-width="1.5"/>`)).join('');
    const circles=nodes.map(n=>{const label=n.value!==null?(n.name==='ID'?'id':n.name==='NUMBER'?'num':n.value):n.name;const info=n.value!==null?`${n.name}: ${n.value}`:n.name;const attr=annotate&&n.attributes?.type?`<text x="${n.x+31}" y="${n.y+53}" text-anchor="middle" font-size="10" fill="currentColor">${escText(n.attributes.type)} · ${escText(n.attributes.value)}</text>`:'';return `<g><title>${escText(info)}${annotate&&n.attributes?.type?` · ${escText(n.attributes.type)} = ${escText(n.attributes.value)}`:''}</title><circle cx="${n.x+31}" cy="${n.y+31}" r="29" fill="var(--ac)" stroke="var(--card)" stroke-width="2"/><text x="${n.x+31}" y="${n.y+35}" text-anchor="middle" font-size="${label.length>5?10:13}" fill="white">${escText(label)}</text>${attr}</g>`}).join('');
    return `<div class="sem-tree"><svg xmlns="http://www.w3.org/2000/svg" width="${width}" height="${height}" viewBox="0 0 ${width} ${height}" role="img" aria-label="${annotate?'Annotated semantic tree':'Parse tree'}">${links}${circles}</svg></div>`;
  }
  function table(rows){return `<div class="sc"><table>${rows.map((r,i)=>`<tr>${r.map(c=>i===0?`<th>${escText(c)}</th>`:`<td>${escText(c)}</td>`).join('')}</tr>`).join('')}</table></div>`}
  function source(){return byId('src-sem')?.value||byId('src')?.value||''}
  function runThrough(step){
    const status=byId('semanticStatus');
    if(step>unlocked+1){status.textContent=`Complete step ${unlocked+1} first.`;return}
    try{result=analyze(source());unlocked=Math.max(unlocked,step);status.innerHTML=`<span class="sem-ok">Step ${step} ready.</span> ${result.diagnostics.length?`<span class="sem-error">${result.diagnostics.map(escText).join(' ')}</span>`:'Parse and semantic checks succeeded.'}`;render(step)}
    catch(e){result=null;unlocked=0;status.innerHTML=`<span class="sem-error">${escText(e.message)}</span> Correct the source and start at step 1.`;['sem-grammar','sem-sdd','sem-tree','sem-annotated'].forEach(id=>{byId(id).innerHTML='';byId(id).classList.remove('active')});document.querySelectorAll('.sem-step-button').forEach(b=>b.classList.remove('active'))}
  }
  function render(step){
    if(step>=1)byId('sem-grammar').innerHTML=`<div class="card"><h3>Step 1 · Unique grammar</h3><p class="mu">This grammar is unambiguous: precedence is encoded by Expr / Term / Factor, and repeated operators associate from left to right.</p><pre>${escText(grammar.join('\n'))}</pre><p><b>Precedence:</b> parentheses → <code>* / %</code> → <code>+ -</code>. Both operator groups are left associative.</p></div>`;
    if(step>=2)byId('sem-sdd').innerHTML=`<div class="card"><h3>Step 2 · Syntax directed definition</h3><p class="mu">The attributes <code>type</code> and <code>value</code> are synthesized from children. Numeric promotion chooses float when either operand is float.</p>${table(sdd)}</div>`;
    if(step>=3)byId('sem-tree').innerHTML=`<div class="card"><h3>Step 3 · Parse tree</h3><p class="mu">The tree records the productions used for this input. Term and Expr nesting makes precedence and associativity visible.</p>${drawTree(result.tree,false)}</div>`;
    if(step>=4){const a=result.attrs;byId('sem-annotated').innerHTML=`<div class="card"><h3>Step 4 · Semantic tree (annotated parse tree)</h3><p class="mu">Each expression node carries its synthesized type and computed value. ${result.diagnostics.length?'<span class="sem-error">Semantic diagnostics are shown below.</span>':'The result passes the semantic checks.'}</p>${drawTree(result.tree,true)}<h3>Semantic result</h3><p><b>Type:</b> <code>${escText(a.type??'—')}</code> · <b>Value:</b> <code>${escText(a.value??'—')}</code></p>${result.symbols.length?`<h3>Declared symbol</h3>${table([['Name','Type','Value'],...result.symbols.map(([name,x])=>[name,x.type,x.value])])}`:''}${result.diagnostics.map(x=>`<div class="sem-diagnostic sem-error">${escText(x)}</div>`).join('')||'<div class="sem-diagnostic sem-ok">No semantic errors.</div>'}<button onclick="downloadSemanticResult()">Download analysis JSON</button></div>`}
    const ids=['sem-grammar','sem-sdd','sem-tree','sem-annotated'];document.querySelectorAll('.sem-output').forEach(el=>el.classList.toggle('active',el.id===ids[step-1]));document.querySelectorAll('.sem-step-button').forEach(b=>b.classList.toggle('active',Number(b.dataset.semStep)===step));
  }
  window.semanticAnalyze=runThrough;
  window.loadSemanticExample=()=>{const example='disease diagnosis = "Influenza";\nint total = 2 + 3 * 4;';byId('src').value=example;byId('src-sem').value=example;runAll();runThrough(1)};
  window.downloadSemanticResult=()=>{if(!result)return;const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([JSON.stringify({grammar,sdd,tree:result.tree,attributes:result.attrs,symbols:result.symbols,diagnostics:result.diagnostics},null,2)],{type:'application/json'}));a.download='semantic-analysis.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000)};
})();
