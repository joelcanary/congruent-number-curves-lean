import json, os, sympy as sp
from sympy import I
# certs.json: the tangent certificates (point P0, forms T, S, R, constants c, D) of each cone.
d=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs.json")))
M,e,a,b,Mp=sp.symbols('M e a b Mp')
def q1(r,s): return r*(a*a-b*b)-2*s*a*b
def q2(r,s): return s*(a*a-b*b)+2*r*a*b
cases={"226 t=2":(15,1,2,2,M),"226 t=226":(15,1,226,226,M),"2 A (G=1,t=-1)":(1,1,-1,-113,M),"2 B (G=113,t=-1, M=113M')":(1,1,-113,-1,Mp)}
L=a+b*I
out={}
for name,(r,s,t1,t2,X) in cases.items():
    QA=t1*X**2-q1(r,s); QE=t2*e**2-q2(r,s); QG=sp.expand(QA+I*QE)
    for cone in ("tA","tE","tG"):
        c=d[name][cone]
        if cone=="tG":
            ev=lambda s_: [sp.sympify(x) for x in sp.sympify(s_)]
            T,S,R=ev(c["T"]),ev(c["S"]),ev(c["R"]); cc=sp.sympify(c["c"])
            vars_=[X,e,L]; Q=QG
        else:
            T,S,R=c["T"],c["S"],c["R"]; cc=c["c"]
            vars_=[X if cone=="tA" else e,a,b]; Q=QA if cone=="tA" else QE
        lin=lambda v: sp.expand(sum(ci*vi for ci,vi in zip(v,vars_)))
        Te,Se,Re=lin(T),lin(S),lin(R)
        diff=sp.expand(Te*Se-cc*Re**2)
        Dq=sp.simplify(diff/Q) if Q!=0 else None
        Dq=sp.nsimplify(sp.expand(Dq))
        assert sp.expand(diff-Dq*Q)==0, (name,cone)
        mat=sp.Matrix([T,S,R]); det=sp.expand(mat.det()); adj=mat.adjugate()
        # find k with det | 226^k
        k=None
        for kk in range(1,12):
            qq=sp.expand(sp.Integer(226)**kk/det)
            re_,im_=sp.re(qq),sp.im(qq)
            if re_.is_integer and im_.is_integer: k=kk; w=qq; break
        print(name,cone,"D=",Dq,"det=",det,"k=",k,"w=",w)
        out[f"{name}|{cone}"]=dict(T=[str(x) for x in T],S=[str(x) for x in S],R=[str(x) for x in R],c=str(cc),D=str(Dq),det=str(det),k=k,w=str(w),adj=[[str(sp.expand(adj[i,j])) for j in range(3)] for i in range(3)])
json.dump(out,open("cones_out.json","w"),indent=1)
