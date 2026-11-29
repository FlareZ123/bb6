#!/usr/bin/env python3
"""Extend the two-stack quotient from single-bit runs to aligned block runs."""
from pathlib import Path

s=Path('stack_search.cpp').read_text().replace('struct Params{int depth,cap,mod;};','struct Params{int block,depth,cap,mod;};').replace('struct Node{U code;','struct Node{string code;')
a=s.index('struct Graph{'); b=s.index('struct State{')
s=s[:a]+'''struct Graph{
 Params p;vector<Node> nodes;unordered_map<string,int> ids;
 explicit Graph(Params x):p(x){add(string(4,0));nodes[0].pops.push_back({0,0});}
 int add(const string& c){auto it=ids.find(c);if(it!=ids.end())return it->second;int i=nodes.size();ids.emplace(c,i);nodes.push_back(Node{c});return i;}
 int push(int i,int b){int j=nodes[i].push[b];if(j>=0)return j;string c=nodes[i].code;int phase=(unsigned char)c[0],v=(unsigned char)c[1];v=(v<<1)|b;phase++;
 if(phase<p.block){c[0]=phase;c[1]=v;}else{c[0]=c[1]=0;int a=(unsigned char)c[2],n=(unsigned char)c[3];if(v==a){if(n)c[3]=n<p.cap+p.mod-1?n+1:p.cap;}else{c.insert(2,1,char(v));c.insert(3,1,char(1));if(c.size()>size_t(2+2*p.depth))c.resize(2+2*p.depth);}}
 j=add(c);nodes[i].push[b]=j;return j;}
};
'''+s[b:]
s=s.replace('for(int n=1;n<=depth;n++)for(int c=1;c<=5;c++)for(int m:{1,2,3,4,6})params.push_back({n,c,m});','for(int b=2;b<=5;b++)for(int n=1;n<=depth;n++)for(int c=1;c<=8;c++)for(int m:{1,2,3,4,5,6,8})params.push_back({b,n,c,m});').replace('double c=1;','double c=p.block;').replace('<<l.depth<<',"<<l.block<<','<<l.depth<<").replace('<<r.depth<<',"<<r.block<<','<<r.depth<<").replace('min(35,','min(80,')
Path('stack_blocks.cpp').write_text(s)

s=Path('emit_stack.py').read_text()
a=s.index('def pushfun');b=s.index('def check',a)
s=s[:a]+'''def pushfun(block,depth,cap,mod):
    def push(x,b):
        phase,v,runs=x
        phase+=1;v=(v<<1)|b
        if phase<block:return phase,v,runs
        a,n=runs[0]
        if v!=a:return 0,0,((v,1),)+runs[:depth-1]
        if n==0:return 0,0,runs
        return 0,0,((a,n+1 if n<cap+mod-1 else cap),)+runs[1:]
    return push

'''+s[b:]
s=s.replace('blank=(0,(0,))','blank=(0,0,((0,0),))').replace('limit=50000','limit=150000')
Path('emit_blocks.py').write_text(s)
