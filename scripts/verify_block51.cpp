// Independent exact CRT traversal for the order-51 threshold.
// Uses direct modular lifts, not the Lean checker's CRT weights.
// Build: c++ -O3 -std=c++17 scripts/verify_block51.cpp -o verify_block51
#include <boost/multiprecision/cpp_int.hpp>
#include <cstdint>
#include <iostream>
#include <vector>
using U = boost::multiprecision::uint256_t;
static const U T = U(1) << 183;
static std::vector<unsigned> primes, branch, inverse;
static std::vector<U> modulus;
static std::uint64_t leaves = 0, positive = 0, admissible = 0;
static void visit(unsigned i, U a) {
    if (i == branch.size()) {
        ++leaves;
        if (a == 0 || a > T) return;
        ++positive;
        for (unsigned p : primes) {
            unsigned r = (a % p).convert_to<unsigned>();
            if (r != 0 && r != p-1) return;
        }
        ++admissible;
        std::cout << "HIT " << a << '\n';
        return;
    }
    unsigned p = branch[i], r = (a % p).convert_to<unsigned>();
    for (unsigned b : {0u, p-1}) {
        unsigned k = ((b+p-r)%p)*inverse[i]%p;
        visit(i+1, a+modulus[i]*k);
    }
}
int main() {
    for (unsigned p=2; primes.size()<51; ++p) {
        bool prime=true;
        for (unsigned q : primes)
            if (p%q==0) {prime=false; break;}
        if (prime) primes.push_back(p);
    }
    U M=1;
    for (auto i=primes.rbegin(); i!=primes.rend() && M<=T; ++i) {
        unsigned p=*i;
        branch.push_back(p); modulus.push_back(M);
        unsigned r=(M%p).convert_to<unsigned>(), inv=0;
        for (unsigned j=1; j<p; ++j)
            if (j*r%p==1) {inv=j; break;}
        if (!inv) return 2;
        inverse.push_back(inv);
        // Fixed inputs: M before multiplication <= 2^183 and p <= 233.
        // Hence all lifted residues and products fit comfortably in 256 bits.
        M*=p;
    }
    if (primes.back()!=233 || M<=T || branch.size()!=25) return 2;
    std::cout << "depth=" << branch.size() << " M=" << M << " T=" << T << '\n';
    visit(0,0);
    std::cout << "leaves=" << leaves << " positive=" << positive
              << " admissible=" << admissible << '\n';
    return leaves==33554432 && positive==21550636 && admissible==0 ? 0 : 1;
}
