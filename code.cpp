#include <bits/stdc++.h>
using namespace std;

struct term {
    int a, b, c, d; // coefficient, exponents of x,sin,cos
    term() : a(0), b(0), c(0), d(0) {}
    term(int _a, int _b, int _c, int _d) : a(_a), b(_b), c(_c), d(_d) {}
    bool operator==(const term &o) const { return b==o.b && c==o.c && d==o.d; }
    bool operator!=(const term &o) const { return !(*this==o); }
};

struct poly {
    int n;
    term *t;
    poly(): n(0), t(NULL) {}
    poly(int _n): n(_n) { t = new term[n]; }
    poly(const poly &p): n(p.n) {
        t = n? new term[n]: NULL;
        for (int i=0;i<n;++i) t[i] = p.t[i];
    }
    poly& operator=(const poly &o){
        if (this==&o) return *this;
        if (t) delete [] t;
        n = o.n;
        t = n? new term[n]: NULL;
        for (int i=0;i<n;++i) t[i] = o.t[i];
        return *this;
    }
    ~poly(){ if (t) delete [] t; }

    void simplify(){
        // combine like terms and sort by (b desc, c desc, d desc)
        if (n==0) return;
        vector<term> v; v.reserve(n);
        for (int i=0;i<n;++i) if (t[i].a!=0) v.push_back(t[i]);
        if (v.empty()) { if (t) { delete [] t; t=NULL; } n=0; return; }
        sort(v.begin(), v.end(), [](const term &x, const term &y){
            if (x.b!=y.b) return x.b>y.b;
            if (x.c!=y.c) return x.c>y.c;
            return x.d>y.d;
        });
        vector<term> u; u.reserve(v.size());
        term cur = v[0];
        for (size_t i=1;i<v.size();++i){
            if (v[i]==cur){ cur.a += v[i].a; }
            else { if (cur.a!=0) u.push_back(cur); cur = v[i]; }
        }
        if (cur.a!=0) u.push_back(cur);
        if (t) { delete [] t; t=NULL; }
        n = (int)u.size();
        if (n==0) return;
        t = new term[n];
        for (int i=0;i<n;++i) t[i] = u[i];
    }

    poly operator+(const poly &o) const {
        poly ans(n + o.n);
        for (int i=0;i<n;++i) ans.t[i] = t[i];
        for (int i=0;i<o.n;++i) ans.t[n+i] = o.t[i];
        ans.simplify();
        return ans;
    }
    poly operator-(const poly &o) const {
        poly ans(n + o.n);
        for (int i=0;i<n;++i) ans.t[i] = t[i];
        for (int i=0;i<o.n;++i){ ans.t[n+i] = o.t[i]; ans.t[n+i].a *= -1; }
        ans.simplify();
        return ans;
    }
    poly operator*(const poly &o) const {
        if (n==0 || o.n==0){ return poly(); }
        poly ans(n * o.n);
        int idx=0;
        for (int i=0;i<n;++i){
            for (int j=0;j<o.n;++j){
                term r;
                long long ca = 1LL * t[i].a * o.t[j].a;
                r.a = (int)ca; // guaranteed in range by statement
                r.b = t[i].b + o.t[j].b;
                r.c = t[i].c + o.t[j].c;
                r.d = t[i].d + o.t[j].d;
                ans.t[idx++] = r;
            }
        }
        ans.simplify();
        return ans;
    }

    poly derivate() const {
        // derivative of sum of terms; product of factors x^b sin^c cos^d -> sum of three components
        vector<term> v; v.reserve(n*3);
        for (int i=0;i<n;++i){
            const term &u = t[i];
            if (u.a==0) continue;
            // d/dx of a * x^b * sin^c * cos^d
            if (u.b>0){
                term r(u.a * u.b, max(0,u.b-1), u.c, u.d);
                v.push_back(r);
            }
            if (u.c>0){
                // c * a * x^b * sin^{c-1} * cos^{d+1}
                term r(u.a * u.c, u.b, u.c-1, u.d+1);
                v.push_back(r);
            }
            if (u.d>0){
                // -d * a * x^b * sin^{1} * cos^{d-1}
                term r(-u.a * u.d, u.b, u.c+1, u.d-1);
                v.push_back(r);
            }
        }
        poly res; res.n = (int)v.size();
        if (res.n==0){ res.t=NULL; return res; }
        res.t = new term[res.n];
        for (int i=0;i<res.n;++i) res.t[i] = v[i];
        res.simplify();
        return res;
    }
};

struct frac {
    poly p, q; // p/q
    frac() {}
    explicit frac(int x){
        p = poly(1); p.t[0] = term(x,0,0,0);
        q = poly(1); q.t[0] = term(1,0,0,0);
    }
    explicit frac(const term &tt){
        p = poly(1); p.t[0] = tt;
        q = poly(1); q.t[0] = term(1,0,0,0);
    }
    frac(const poly &_p, const poly &_q): p(_p), q(_q) {}

    frac operator+(const frac &o) const { return frac(p*o.q + q*o.p, q*o.q); }
    frac operator-(const frac &o) const { return frac(p*o.q - q*o.p, q*o.q); }
    frac operator*(const frac &o) const { return frac(p*o.p, q*o.q); }
    frac operator/(const frac &o) const { return frac(p*o.q, q*o.p); }

    frac derivate() const {
        // (p/q)' = (p' q - q' p) / (q q)
        poly pp = p.derivate();
        poly qq = q.derivate();
        poly num = pp * q - qq * p;
        poly den = q * q;
        return frac(num, den);
    }
};

// Tokenizer and parser
enum TokType { T_NUM, T_X, T_SIN, T_COS, T_PLUS, T_MINUS, T_MUL, T_DIV, T_LP, T_RP, T_END };
struct Token { TokType type; int val; Token(TokType t=T_END,int v=0):type(t),val(v){} };

struct Lexer {
    const string &s; int n; int i; vector<Token> toks;
    Lexer(const string &str): s(str), n((int)str.size()), i(0) {}

    static bool isdigitc(char c){ return c>='0'&&c<='9'; }

    void pushImplicitMulIfNeeded(){
        if (toks.empty()) return;
        TokType prev = toks.back().type;
        auto canEnd = (prev==T_NUM||prev==T_X||prev==T_SIN||prev==T_COS||prev==T_RP);
        // Lookahead current char category
        if (i>=n) return;
        char c = s[i];
        bool startsSin = false, startsCos = false;
        if (c=='s' && i+2<n && s[i+1]=='i' && s[i+2]=='n') startsSin = true;
        if (c=='c' && i+2<n && s[i+1]=='o' && s[i+2]=='s') startsCos = true;
        bool canStart = false;
        if (c=='('||c=='x'||isdigitc(c)) canStart = true;
        if (startsSin||startsCos) canStart = true;
        // Also handle a leading '-' as unary negative number/term: we should NOT insert mul before '-'
        if (canEnd && canStart) {
            // But if previous token is operator, no; already ensured canEnd
            toks.emplace_back(T_MUL,0);
        }
    }

    void lex(){
        while (i<n){
            char c = s[i];
            if (c=='+'){ toks.emplace_back(T_PLUS,0); ++i; continue; }
            if (c=='-'){ toks.emplace_back(T_MINUS,0); ++i; continue; }
            if (c=='*'){ toks.emplace_back(T_MUL,0); ++i; continue; }
            if (c=='/'){ toks.emplace_back(T_DIV,0); ++i; continue; }
            if (c=='('){ toks.emplace_back(T_LP,0); ++i; continue; }
            if (c==')'){ toks.emplace_back(T_RP,0); ++i; continue; }
            if (c=='x'){
                // x or x^n
                pushImplicitMulIfNeeded();
                ++i; int pow=1;
                if (i<n && s[i]=='^'){
                    ++i; int sign=1; // powers are non-negative per spec
                    int val=0; while (i<n && isdigitc(s[i])){ val = val*10 + (s[i]-'0'); ++i; }
                    pow = val;
                }
                toks.emplace_back(T_X, pow);
                continue;
            }
            if (isdigitc(c)){
                // number literal
                pushImplicitMulIfNeeded();
                long long val=0; while (i<n && isdigitc(s[i])){ val = val*10 + (s[i]-'0'); ++i; }
                toks.emplace_back(T_NUM, (int)val);
                continue;
            }
            if (c=='s' && i+2<n && s[i+1]=='i' && s[i+2]=='n'){
                // sin^nx or sinx
                pushImplicitMulIfNeeded();
                i+=3; int pow=1;
                if (i<n && s[i]=='^'){
                    ++i; int val=0; while (i<n && isdigitc(s[i])){ val = val*10 + (s[i]-'0'); ++i; }
                    pow = val;
                }
                // expect 'x'
                if (i<n && s[i]=='x') ++i; // guaranteed legal
                toks.emplace_back(T_SIN, pow);
                continue;
            }
            if (c=='c' && i+2<n && s[i+1]=='o' && s[i+2]=='s'){
                // cos^nx or cosx
                pushImplicitMulIfNeeded();
                i+=3; int pow=1;
                if (i<n && s[i]=='^'){
                    ++i; int val=0; while (i<n && isdigitc(s[i])){ val = val*10 + (s[i]-'0'); ++i; }
                    pow = val;
                }
                if (i<n && s[i]=='x') ++i;
                toks.emplace_back(T_COS, pow);
                continue;
            }
            // spaces should not appear; otherwise skip
            ++i;
        }
        toks.emplace_back(T_END,0);
        // Second pass to insert implicit * between tokens where adjacency occurred but not caught (e.g., )(
        // Our pushImplicitMulIfNeeded handles most pre-token starts; but for ")(" we need between RP and LP.
        vector<Token> out; out.reserve(toks.size()*2);
        auto isFactorEnd=[&](TokType t){ return t==T_NUM||t==T_X||t==T_SIN||t==T_COS||t==T_RP; };
        auto isFactorStart=[&](TokType t){ return t==T_NUM||t==T_X||t==T_SIN||t==T_COS||t==T_LP; };
        for (size_t k=0;k<toks.size();++k){
            if (!out.empty()){
                TokType prev = out.back().type;
                TokType cur = toks[k].type;
                if (isFactorEnd(prev) && isFactorStart(cur)){
                    out.emplace_back(T_MUL,0);
                }
            }
            out.push_back(toks[k]);
        }
        toks.swap(out);
    }
};

struct Parser {
    vector<Token> t; int i;
    Parser(const vector<Token>& toks): t(toks), i(0) {}

    Token& cur(){ return t[i]; }
    bool eat(TokType ty){ if (cur().type==ty){ ++i; return true; } return false; }

    frac parseExpr(){
        frac v = parseTerm();
        while (true){
            if (eat(T_PLUS)){ frac r = parseTerm(); v = v + r; }
            else if (eat(T_MINUS)){ frac r = parseTerm(); v = v - r; }
            else break;
        }
        return v;
    }
    frac parseTerm(){
        frac v = parseUnary();
        while (true){
            if (eat(T_MUL)){ frac r = parseUnary(); v = v * r; }
            else if (eat(T_DIV)){ frac r = parseUnary(); v = v / r; }
            else break;
        }
        return v;
    }
    frac parseUnary(){
        if (eat(T_PLUS)) return parseUnary();
        if (eat(T_MINUS)){
            frac zero(0); frac r = parseUnary(); return zero - r;
        }
        return parsePrimary();
    }
    frac parsePrimary(){
        if (eat(T_LP)){
            frac v = parseExpr();
            eat(T_RP); // assume valid
            return v;
        }
        Token &c = cur();
        if (c.type==T_NUM){ int val=c.val; ++i; return frac(val); }
        if (c.type==T_X){ int b=c.val; ++i; return frac(term(1,b,0,0)); }
        if (c.type==T_SIN){ int cexp=c.val; ++i; return frac(term(1,0,cexp,0)); }
        if (c.type==T_COS){ int dexp=c.val; ++i; return frac(term(1,0,0,dexp)); }
        // Shouldn't reach here in valid input; return 0
        ++i; return frac(0);
    }
};

static void print_poly(const poly &p, string &out){
    if (p.n==0){ out += "0"; return; }
    // ensure sorted
    vector<term> v; v.reserve(p.n);
    for (int i=0;i<p.n;++i) if (p.t[i].a!=0) v.push_back(p.t[i]);
    if (v.empty()){ out += "0"; return; }
    sort(v.begin(), v.end(), [](const term &x, const term &y){
        if (x.b!=y.b) return x.b>y.b; if (x.c!=y.c) return x.c>y.c; return x.d>y.d; });
    bool first=true;
    for (auto &u: v){
        if (u.a==0) continue;
        int sign = (u.a<0?-1:1);
        long long absA = u.a<0? -(long long)u.a : (long long)u.a;
        bool isConst = (u.b==0 && u.c==0 && u.d==0);
        // sign
        if (first){ if (sign<0) out += "-"; }
        else { out += (sign<0?"-":"+"); }
        // coefficient
        if (isConst){ out += to_string((long long)absA); }
        else {
            if (absA!=1) out += to_string((long long)absA);
        }
        // variables in order x, sin, cos
        if (u.b>0){ out += "x"; if (u.b>1){ out += "^"; out += to_string(u.b); } }
        if (u.c>0){ out += "sin"; if (u.c>1){ out += "^"; out += to_string(u.c); } out += "x"; }
        if (u.d>0){ out += "cos"; if (u.d>1){ out += "^"; out += to_string(u.d); } out += "x"; }
        first=false;
    }
    if (first){ // all zero
        out += "0";
    }
}

static void print_frac(const frac &f, string &out){
    // handle zero numerator
    poly pn = f.p; poly qn = f.q; // copies
    pn.simplify(); qn.simplify();
    if (pn.n==0){ out += "0"; return; }
    // if denominator == 1
    bool den_is_one = false;
    if (qn.n==1){ const term &tt = qn.t[0]; if (tt.a==1 && tt.b==0 && tt.c==0 && tt.d==0) den_is_one = true; }
    if (den_is_one){
        print_poly(pn, out);
        return;
    }
    // otherwise print (s1)/(s2) with parentheses if multiple terms
    bool num_multi = pn.n>1;
    bool den_multi = qn.n>1;
    if (num_multi){ out += "("; }
    print_poly(pn, out);
    if (num_multi){ out += ")"; }
    out += "/";
    if (den_multi){ out += "("; }
    print_poly(qn, out);
    if (den_multi){ out += ")"; }
}

int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    string str; if (!(cin>>str)) return 0;
    Lexer lx(str); lx.lex();
    Parser ps(lx.toks);
    frac f = ps.parseExpr();
    // ensure simplified polys in fraction
    f.p.simplify(); f.q.simplify();
    frac d = f.derivate();
    d.p.simplify(); d.q.simplify();
    string g, h;
    print_frac(f, g);
    print_frac(d, h);
    cout << g << '\n' << h << '\n';
    return 0;
}
