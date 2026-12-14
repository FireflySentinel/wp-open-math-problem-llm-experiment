// Independent check by autocorrelation and two partial sums. Compile with
// clang++ -O3 -std=c++17 direct.cpp -o direct && ./direct < witness.json
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <sstream>
#include <string>
#include <vector>

using I = __int128_t;
using Z = std::int64_t;
constexpr int N = 54784;
constexpr Z D = Z(1) << 50;

std::string digits(I v) {
    std::string t;
    do { t.push_back(char('0' + v % 10)); v /= 10; } while (v);
    std::reverse(t.begin(), t.end());
    return t;
}

int main() {
    const std::string raw((std::istreambuf_iterator<char>(std::cin)), {});
    auto key = raw.find("\"H\"");
    auto left = raw.find('[', key);
    auto right = raw.find(']', left);
    if (right == std::string::npos) return 1;
    std::istringstream in(raw.substr(left + 1, right - left - 1));
    std::vector<Z> q(N);
    std::vector<I> prefix(N + 1);
    for (int i = 0; i < N; ++i) {
        char comma;
        if (i && (!(in >> comma) || comma != ',')) return 2;
        if (!(in >> q[i]) || q[i] < 0 || q[i] > D) return 3;
        prefix[i+1] = prefix[i] + q[i];
    }
    char extra;
    if ((in >> extra) || 2 * prefix[N] != I(N)*D) return 5;
    I best = -1, second = -1;
    int kbest = 0, ksecond = 0;
    auto record = [&](int k, I t) {
        if (t > best) { std::swap(t, best); std::swap(k, kbest); }
        if (t > second) { second = t; ksecond = k; }
    };
    for (int k = 0; k < N; ++k) {
        I a = 0;
        for (int i = 0; i < N-k; ++i) a += I(q[i])*q[i+k];
        record(k, D * prefix[N-k] - a);
        if (k) record(-k, D * (prefix[N] - prefix[k]) - a);
    }
    std::cout << kbest << ' ' << digits(best) << '\n'
              << ksecond << ' ' << digits(second) << '\n';
    return !(kbest == -15664 && digits(best) == "13224609047328062227366477217684175"
          && ksecond == -15665 && digits(second) == "13224609047328028604881824449996110");
}
