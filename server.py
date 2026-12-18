from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import os,json
from parser_lab import analyze
os.chdir(Path(__file__).parent)
class Handler(SimpleHTTPRequestHandler):
 def end_headers(self):
  self.send_header("Cache-Control", "no-store")
  super().end_headers()
 def do_POST(self):
  try:
   if self.path!='/api/parser':raise ValueError('Unknown endpoint')
   n=int(self.headers['Content-Length']);assert n<20000
   d=json.loads(self.rfile.read(n));assert d['mode'] in ['LL(1)','LR(0)','SLR(1)','CLR(1)','LALR(1)','Operator Precedence'];result=analyze(d['mode'],d['source']);status=200
  except Exception as e:result={'error':str(e)};status=400
  self.send_response(status);self.send_header('Content-Type','application/json');self.end_headers();self.wfile.write(json.dumps(result).encode())
if __name__=='__main__':
 print('Open http://localhost:8011');ThreadingHTTPServer(('127.0.0.1',8011),Handler).serve_forever()
