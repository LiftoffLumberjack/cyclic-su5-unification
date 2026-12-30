// Independent direct traversal of all nonempty pairs of charge sets for n=1..12.
// No singleton pruning, gcd criterion, formula or cross-record inference.
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
using U = unsigned;
int n;
U all;
U shift(U mask, int x) {
    int a = (x % n + n) % n;
    return ((mask << a) | (mask >> (n-a))) & all;
}
U add(U a,U b){
    U result=0;
    for(; b; b&=b-1) result|=shift(a,__builtin_ctz(b));
    return result;
}
std::string toset(U a) {
    std::string s;
    for(; a; a&=a-1) {
        if(!s.empty()) s+=' ';
        s+=std::to_string(__builtin_ctz(a));
    }
    return s;
}
int main() {
    std::cout<<"n,d,u,F,T,depth,w3direct,w3reachable\n";
    for(n=1;n<=12;++n) {
        all=(1u<<n)-1;
        std::vector<U> twice(all+1),thrice(all+1);
        for(U a=1;a<=all;++a) {
            twice[a]=add(a,a);
            thrice[a]=add(twice[a],a);
        }
        uint64_t checked=0, pass=0, safe=0;
        for(U f=1;f<=all;++f) for(U t=1;t<=all;++t) {
            checked+=n*n;
            U lam=add(twice[f],t), w1=add(f,thrice[t]);
            if((lam&1)||(w1&1)||(twice[t]&f)) continue; // also K1
            U ft=add(f,t);
            for(int u=0;u<n;++u) {
                U beta=shift(f,-u);
                if(beta&1) continue;
                U top=shift(twice[t],-u);
                for(int d=0;d<n;++d) {
                    if(d==u || (shift(t,d+u)&1)) continue; // mu and K2
                    U S=shift(1,d-u)|beta|lam|w1|shift(thrice[t],d)|shift(f,d-2*u);
                    if(S&1) continue;
                    U y=top|shift(ft,d), reached=1, frontier=1;
                    int steps=0;
                    while(frontier && !(reached&S)){
                        frontier=add(frontier,y)&~reached;
                        reached|=frontier;
                        ++steps;
                    }
                    if(!(reached&S)) steps=-1;
                    if(steps>=0 && steps<=4) continue;
                    ++pass;
                    safe+=(steps<0);
                    U w3=shift(twice[f],-2*u);
                    std::cout<<n<<','<<d<<','<<u<<','<<toset(f)<<','<<toset(t)<<','<<steps<<','<<(w3&1)<<','<<(steps<0 && (w3&reached))<<'\n';
                }
            }
        }
        std::cerr<<n<<" "<<checked<<" "<<pass<<" "<<safe<<'\n';
    }
}
