// Minimal RUP checker. Input: a number of instances, then for each,
// <variables> <input clauses> <derived clauses> and signed clauses ending in 0.
// Deletions are not needed. A learned clause is added only after falsifying
// all of its literals leads to a unit propagation conflict.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Clause = std::vector<int>;
void need(bool t, const std::string& why) {
    if (!t) throw std::runtime_error(why);
}

struct Checker {
    int n;
    std::vector<Clause> clauses;
    std::vector<std::vector<int>> watch;
    std::vector<signed char> state;
    std::vector<int> units,trail;
    bool bottom=false;
    std::uint64_t implications=0;

    explicit Checker(int n) : n(n),watch(2*n+1),state(n+1) {}

    Clause read() const {
        Clause c;
        for (;;) {
            int v;
            need(bool(std::cin>>v),"truncated input");
            if (!v) return c;
            need(-n<=v && v<=n,"out of range variable");
            if (std::find(c.begin(),c.end(),v)==c.end()) c.push_back(v);
        }
    }

    void add(Clause c) {
        for (int i:c)
            if (std::find(c.begin(),c.end(),-i)!=c.end()) return;
        if (c.empty()) { bottom=true;return; }
        if (c.size()==1) { units.push_back(c[0]);return; }
        int k=int(clauses.size());
        watch[n+c[0]].push_back(k);
        watch[n+c[1]].push_back(k);
        clauses.push_back(std::move(c));
    }

    int value(int l) const {return l>0?state[l]:-state[-l];}
    bool assign(int l) {
        int v=value(l);
        if (v) return v>0;
        state[std::abs(l)]=l>0?1:-1;
        trail.push_back(l);
        return true;
    }

    bool rup(const Clause& c) {
        if (bottom) return true;
        for (int l:trail) state[std::abs(l)]=0;
        trail.clear();
        for (int l:c) if (!assign(-l)) return true;
        for (int l:units) if (!assign(l)) return true;

        for (size_t i=0;i<trail.size();i++) {
            int dead=-trail[i];
            auto& ids=watch[n+dead];
            for (size_t j=0;j<ids.size();) {
                int k=ids[j];
                Clause& d=clauses[k];
                if (d[1]==dead) std::swap(d[0],d[1]);
                need(d[0]==dead,"watch invariant");
                if (value(d[1])==1) {j++;continue;}
                size_t h=2;
                while (h<d.size() && value(d[h])==-1) h++;
                if (h<d.size()) {
                    std::swap(d[h],d[0]);
                    watch[n+d[0]].push_back(k);
                    ids[j]=ids.back();
                    ids.pop_back();
                } else {
                    if (!assign(d[1])) return true;
                    implications++;
                    j++;
                }
            }
        }
        return false;
    }
};

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int count=0,which=0,line=0;
    try {
        need(bool(std::cin>>count) && count>0,"no cases");
        std::uint64_t steps=0,learned=0;
        for (which=1;which<=count;which++) {
            int n,m,r;
            need(bool(std::cin>>n>>m>>r) && n>0 && n<=1000000 &&
                    m>0 && r>0,"malformed header");
            Checker s(n);
            for (line=0;line<m;line++) s.add(s.read());
            for (line=1;line<=r;line++) {
                Clause proof=s.read();
                need(proof.empty()==(line==r),"expected one final empty clause");
                need(s.rup(proof),"no unit conflict");
                s.add(std::move(proof));
                learned++;
            }
            steps+=s.implications;
        }
        std::cin>>std::ws;
        need(std::cin.eof(),"trailing data");
        std::cout<<"PASS "<<count<<" refutations, "<<learned
                 <<" derived clauses, "<<steps<<" unit propagations.\n";
    } catch (const std::exception& e) {
        std::cerr<<"REJECT case "<<which<<" item "<<line<<" "<<e.what()<<"\n";
        return 1;
    }
}

