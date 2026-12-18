from collections import defaultdict, deque
import re
# Expression grammar, deliberately not advertised as the full DSL grammar.
P=[("S'",('E',)),('E',('E','+','T')),('E',('E','-','T')),('E',('T',)),('T',('T','*','F')),('T',('T','/','F')),('T',('F',)),('F',('(','E',')')),('F',('id',))]
N={a for a,b in P}; terms={x for a,b in P for x in b}-N|{'$'}
first={x:{x} for x in terms}; first.update({x:set() for x in N})
while True:
 old=str(first)
 for a,b in P:first[a]|=first[b[0]]
 if old==str(first):break
follow={x:set() for x in N};follow['E'].add('$')
while True:
 old={x:f.copy() for x,f in follow.items()}
 for a,b in P:
  for i,x in enumerate(b):
   if x in N:follow[x]|=first[b[i+1]] if i+1<len(b) else follow[a]
 if old==follow:break

def lr(mode, tokens):
 canonical=mode in ('CLR(1)','LALR(1)')
 def closure(items):
  s=set(items)
  while True:
   old=len(s)
   for p,d,l in list(s):
    b=P[p][1]
    if d<len(b) and b[d] in N:
     for j,(a,_) in enumerate(P):
      if a==b[d]:
       for z in (first[b[d+1]] if d+1<len(b) else {l}) if canonical else {''}:s.add((j,0,z))
   if len(s)==old:return frozenset(s)
 states=[closure([(0,0,'$' if canonical else '')])];edges={}
 for i,s in enumerate(states):
  for x in sorted({P[p][1][d] for p,d,l in s if d<len(P[p][1])}):
   t=closure((p,d+1,l) for p,d,l in s if d<len(P[p][1]) and P[p][1][d]==x)
   if t not in states:states.append(t)
   edges[i,x]=states.index(t)
 if mode=='LALR(1)':
  cores=[]; merged=[]; mapping={}
  for i,s in enumerate(states):
   c=frozenset((p,d) for p,d,l in s)
   if c not in cores:cores.append(c);merged.append(set())
   j=cores.index(c);mapping[i]=j;merged[j].update(s)
  states=merged;edges={(mapping[i],x):mapping[j] for (i,x),j in edges.items()}
 action=defaultdict(set)
 for (i,x),j in edges.items():
  if x in terms:action[i,x].add('s'+str(j))
 for i,s in enumerate(states):
  for p,d,l in s:
   a,b=P[p]
   if d==len(b):
    if p==0:action[i,'$'].add('accept')
    else:
     for x in ({l} if canonical else follow[a] if mode=='SLR(1)' else terms):action[i,x].add('r'+str(p))
 conflicts=[f'I{i}, {x}: {", ".join(sorted(v))}' for (i,x),v in action.items() if len(v)>1]
 trace=[];stack=[0];pos=0;accepted=False;nodes=[]
 if not conflicts:
  for _ in range(10000):
   x=tokens[pos];v=next(iter(action.get((stack[-1],x),[])),'error');trace.append([str(stack), ' '.join(tokens[pos:]),v])
   if v=='accept':accepted=True;break
   if v=='error':break
   if v[0]=='s':stack.append(int(v[1:]));nodes.append({'name':x});pos+=1
   else:
    a,b=P[int(v[1:])];children=nodes[-len(b):];del nodes[-len(b):];del stack[-len(b):];nodes.append({'name':a,'children':children});stack.append(edges[stack[-1],a])
 return dict(accepted=accepted,conflicts=conflicts,trace=trace,tree=nodes[-1] if accepted else None,states=[[f'{P[p][0]} → '+ ' '.join(list(P[p][1][:d])+['•']+list(P[p][1][d:]))+(f' , {l}' if l else '') for p,d,l in sorted(s)] for s in states],table=[[i,x,' / '.join(sorted(v))] for (i,x),v in sorted(action.items())]+[[i,x,str(j)] for (i,x),j in sorted(edges.items()) if x in N],grammar=[a+' → '+' '.join(b) for a,b in P])

def ll(tokens):
 g={'E': [('T','Q')],'Q':[('+','T','Q'),('-','T','Q'),()], 'T':[('F','R')],'R':[('*','F','R'),('/','F','R'),()], 'F':[('(','E',')'),('id',)]}
 table={('E',x):g['E'][0] for x in ['(','id']};table.update({('T',x):g['T'][0] for x in ['(','id']});table.update({('F','('):g['F'][0],('F','id'):g['F'][1]})
 for n,ops,ends in [('Q','+-',')$'),('R','*/','+-)$')]:
  for i,x in enumerate(ops):table[n,x]=g[n][i]
  for x in ends:table[n,x]=()
 root={'name':'E'};stack=[('$',{}),('E',root)];pos=0;trace=[];accepted=False
 while stack:
  x,node=stack.pop();t=tokens[pos];step='error'
  if x==t:step='match '+t;pos+=1;accepted=x=='$'
  elif (x,t) in table:
   b=table[x,t];step=x+' → '+(' '.join(b) or 'ε');node['children']=[{'name':y} for y in b] or [{'name':'ε'}];stack.extend(reversed(list(zip(b,node['children']))))
  trace.append([str([a for a,n in stack]),' '.join(tokens[pos:]),step])
  if step=='error':break
 return dict(accepted=accepted,conflicts=[],trace=trace,tree=root if accepted else None,states=[],table=[[a,b,' '.join(c) or 'ε'] for (a,b),c in sorted(table.items())],grammar=[a+' → '+ ' | '.join(' '.join(b) or 'ε' for b in bs) for a,bs in g.items()])

def analyze(mode,source):
 parts=re.findall(r'\d+(?:\.\d+)?|[A-Za-z_]\w*|\S',source)
 tokens=['id' if re.fullmatch(r'\d+(?:\.\d+)?|[A-Za-z_]\w*',x) else x for x in parts]+['$']
 if '$' in tokens[:-1]:raise ValueError('Unexpected end marker')
 return ll(tokens) if mode=='LL(1)' else lr(mode,tokens)

# Recursive predictive LL(1), with explicit call-stack trace.
def ll_recursive(tokens):
 g={'E':[('T','Q')],'Q':[('+','T','Q'),('-','T','Q'),()], 'T':[('F','R')],'R':[('*','F','R'),('/','F','R'),()], 'F':[('(','E',')'),('id',)]}
 table={(n,t):g[n][0] for n in ('E','T') for t in ('id','(')}
 table.update({('F','('):g['F'][0],('F','id'):g['F'][1]})
 for n,ops,ends in [('Q','+-',')$'),('R','*/','+-)$')]:
  for i,t in enumerate(ops):table[n,t]=g[n][i]
  for t in ends:table[n,t]=()
 pos=0;trace=[];stack=[]
 def visit(x):
  nonlocal pos
  stack.append(x);t=tokens[pos]
  if x in g:
   if (x,t) not in table:raise ValueError('No production for '+x+' / '+t)
   b=table[x,t];trace.append([str(stack),' '.join(tokens[pos:]),x+' → '+(' '.join(b) or 'ε')]);children=[visit(y) for y in b] or [{'name':'ε'}]
  else:
   if x!=t:raise ValueError('Expected '+x+', found '+t)
   trace.append([str(stack),' '.join(tokens[pos:]),'match '+t]);pos+=1;children=[]
  stack.pop();return {'name':x,'children':children}
 try:
  root=visit('E');accepted=tokens[pos]=='$'
  if not accepted:raise ValueError('Unexpected trailing input')
 except (ValueError,RecursionError) as e:
  accepted=False;root=None;trace.append([str(stack),' '.join(tokens[pos:]),str(e)])
 return dict(accepted=accepted,conflicts=[],trace=trace,tree=root,states=[],table=[[a,b,' '.join(c) or 'ε'] for (a,b),c in sorted(table.items())],grammar=[a+' → '+' | '.join(' '.join(b) or 'ε' for b in bs) for a,bs in g.items()])

def precedence(tokens):
 # Operator grammar; unit productions are collapsed to a generic N during reduction.
 rules=P[1:]; nts={a for a,b in rules}; fv={a:set() for a in nts};lv={a:set() for a in nts}
 for sets,rev in [(fv,False),(lv,True)]:
  while True:
   old=sum(map(len,sets.values()))
   for a,b in rules:
    b=b[::-1] if rev else b
    if b[0] not in nts:sets[a].add(b[0])
    else:
     sets[a]|=sets[b[0]]
     if len(b)>1 and b[1] not in nts:sets[a].add(b[1])
   if old==sum(map(len,sets.values())):break
 rel=defaultdict(set)
 for a,b in rules:
  for i,x in enumerate(b[:-1]):
   y=b[i+1]
   if x not in nts and y not in nts:rel[x,y].add('=')
   if x not in nts and y in nts:
    for z in fv[y]:rel[x,z].add('<')
    if i+2<len(b) and b[i+2] not in nts:rel[x,b[i+2]].add('=')
   if x in nts and y not in nts:
    for z in lv[x]:rel[z,y].add('>')
 for x in fv['E']:rel['$',x].add('<')
 for x in lv['E']:rel[x,'$'].add('>')
 conflicts=[str(k) for k,v in rel.items() if len(v)>1];stack=['$'];nodes=[None];pos=0;trace=[];accepted=False
 handles={tuple('N' if x in nts else x for x in b) for a,b in rules if not(len(b)==1 and b[0] in nts)}
 for _ in range(10000):
  t=tokens[pos]; inds=[i for i,x in enumerate(stack) if x!='N'];j=inds[-1];a=stack[j]
  if stack==['$','N'] and t=='$':accepted=True;trace.append([str(stack),'$','accept']);break
  r=next(iter(rel.get((a,t),[])),'?')
  trace.append([str(stack),' '.join(tokens[pos:]),a+' '+r+' '+t])
  if conflicts:break
  if r in ('<','=') and t!='$':stack.append(t);nodes.append({'name':t});pos+=1
  elif r=='>':
   k=len(inds)-1
   while k>0 and '<' not in rel.get((stack[inds[k-1]],stack[inds[k]]),set()):k-=1
   if k==0:break
   start=inds[k-1]+1;h=tuple(stack[start:])
   if h not in handles:trace.append([str(stack),' '.join(tokens[pos:]),'Invalid handle '+str(h)]);break
   children=nodes[start:];stack[start:]=['N'];nodes[start:]=[{'name':'N','children':children}];trace.append([str(stack),' '.join(tokens[pos:]),'Reduce '+' '.join(h)])
  else:break
 return dict(accepted=accepted,conflicts=conflicts,trace=trace,tree=nodes[-1] if accepted else None,states=[['FIRSTVT('+a+') = '+', '.join(sorted(fv[a])),'LASTVT('+a+') = '+', '.join(sorted(lv[a]))] for a in sorted(nts)],table=[[a,b,' / '.join(sorted(v))] for (a,b),v in sorted(rel.items())],grammar=[a+' → '+' '.join(b) for a,b in rules])

old_analyze=analyze
def analyze(mode,source):
 parts=re.findall(r'\d+(?:\.\d+)?|[A-Za-z_]\w*|\S',source)
 tokens=['id' if re.fullmatch(r'\d+(?:\.\d+)?|[A-Za-z_]\w*',x) else x for x in parts]+['$']
 if '$' in tokens[:-1]:raise ValueError('Unexpected end marker')
 if mode=='LL(1)':return ll_recursive(tokens)
 if mode=='Operator Precedence':return precedence(tokens)
 return old_analyze(mode,source)

# Matrix and diagnostics for the reference operator grammar (extended with - and /).
_base_precedence=precedence
def precedence(tokens):
 r=_base_precedence(tokens)
 symbols=['+','*','(',')','id','$','-','/']
 rel={(a,b):v for a,b,v in r['table']}
 r['matrix']={'symbols':symbols,'rows':[[a]+['accept' if a==b=='$' else rel.get((a,b),'—') for b in symbols] for a in symbols]}
 diagnostic=''
 if not r['accepted']:
  if len(tokens)==1:diagnostic='Empty expression: an operand is required.'
  elif any(a=='(' and b==')' for a,b in zip(tokens,tokens[1:])):diagnostic='Empty parentheses (): equality is a special delimiter relation, but there is no ( N ) handle.'
  elif tokens.count('(')!=tokens.count(')'):diagnostic='Unbalanced parentheses: missing or extra closing delimiter.'
  elif any(a=='id' and b=='id' for a,b in zip(tokens,tokens[1:])):diagnostic='Adjacent operands: id / id is undefined; an operator is required.'
  elif any(a in '+-*/' and b in '+-*/)$' for a,b in zip(tokens,tokens[1:])):diagnostic='Missing operand or consecutive operators; unary operators are not in this grammar.'
  else:diagnostic='Undefined relation or invalid reduction handle. Inspect the final trace step.'
 r['diagnostic']=diagnostic
 r['special_cases']=[{'input':x,'expected':e,'description':d} for x,e,d in [('id + id $','Accepted','Valid binary expression; reduce to one nonterminal before accepting.'),('id id $','Rejected','Adjacent operands have no precedence relation.'),('( id + id * ( id * id ) ) $','Accepted','Nested parentheses use equality and multiplication binds more tightly.'),('() $','Rejected','Empty parentheses do not match a production.'),('(id + id $','Rejected','Missing closing parenthesis.'),('id + $','Rejected','Missing right operand.'),('id * + id $','Rejected','Consecutive binary operators.'),('id ( id ) $','Rejected','Missing operator before opening parenthesis.')]]
 return r
_prev_analyze=analyze
def analyze(mode,source):
 if mode=='Operator Precedence':
  source=source.strip()
  if source.endswith('$'):source=source[:-1]
  if '$' in source:raise ValueError('End marker must occur only at the end')
 return _prev_analyze(mode,source)
