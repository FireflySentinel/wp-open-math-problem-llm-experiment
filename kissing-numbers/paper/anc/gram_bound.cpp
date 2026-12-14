// Integer Bernstein proof for the polynomial supplied by verify_upper.py.
// One unit in a control value is 2^(-72). All enclosures are one-sided.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using I = __int128;
using L = std::int64_t;
using std::array;
using std::vector;

[[noreturn]] void fail(const char *why) {
  std::cerr << why << '\n';
  std::exit(1);
}

constexpr int K = 33;
constexpr L E = L(1) << K;
bool monochrome = false;
struct Box {
  array<L, 3> a, b;
  bool ordered() const { return a[0] <= b[1] && a[1] <= b[2] && a[0] <= b[2]; }
  bool can_be_monochrome() const {
    constexpr L h = E / 16;
    bool red = true, blue = true;
    for (int i = 0; i < 3; ++i) {
      red &= a[i] <= h && b[i] >= -h;
      blue &= a[i] < -h || b[i] > h;
    }
    return red || blue;
  }
};

// Tensor Bernstein coefficients of 1 + 2xyz - x^2 - y^2 - z^2,
// scaled by the positive integer d^3(d-1) E^3.
template <int d> struct Gram {
  L x[3][d + 1];
  I y[3][d + 1];
  Gram(const Box &B) {
    for (int r = 0; r < 3; ++r)
      for (int i = 0; i <= d; ++i) {
        I a = B.a[r], b = B.b[r];
        L z = (d - i) * a + i * b;
        x[r][i] = z;
        y[r][i] = (I(z) * z - (d - i) * a * a - i * b * b) * d * d * E;
      }
  }
  I at(int i, int j, int k) const {
    I c = I(d) * d * d * (d - 1) * E * E * E;
    return c + 2 * I(d - 1) * x[0][i] * x[1][j] * x[2][k] - y[0][i] - y[1][j] -
           y[2][k];
  }
  array<I, 2> bounds() const {
    I lo = at(0, 0, 0), hi = lo;
    for (int i = 0; i <= d; ++i)
      for (int j = 0; j <= d; ++j)
        for (int k = 0; k <= d; ++k) {
          I v = at(i, j, k);
          lo = std::min(lo, v);
          hi = std::max(hi, v);
        }
    return {lo, hi};
  }
};

template <int d> struct Proof {
  static constexpr int m = d + 1, P = m * m, N = m * P;
  // On a boundary box, prove q - c det >= 0 for some nonnegative c
  // by intersecting the coefficient ratio intervals.
  // The tensor order at depth h is (h,h+1,h+2) mod 3.
  static bool multiplier(const Box &B, const vector<L> &q, int h) {
    Gram<d> G(B);
    L low = 0, ld = 1, high = 1, hd = 0;
    int pos = 0;
    for (int i = 0; i < m; ++i)
      for (int j = 0; j < m; ++j)
        for (int k = 0; k < m; ++k) {
          I t = h % 3 == 0 ? G.at(i, j, k)
                           : (h % 3 == 1 ? G.at(k, i, j) : G.at(j, k, i));
          // ceil(t/2^60) is an upper enclosure for the scaled determinant.
          L v = -((-t) >> 60);
          L u = q[pos++];
          if (u < 0) {
            if (v >= 0)
              return false;
            if (I(-u) * ld > I(low) * (-v)) {
              low = -u;
              ld = -v;
            }
          } else if (v > 0 && I(u) * hd < I(high) * v) {
            high = u;
            hd = v;
          }
          if (I(low) * hd > I(high) * ld)
            return false;
        }
    return true;
  }
  template <class T>
  static void subdivide(const vector<T> &src, vector<T> &left,
                        vector<T> &right) {
    // For each fixed pair of trailing indices, de Casteljau at one half.
    // Transpose as we go so the next axis is contiguous by planes.
    for (int j = 0; j < m; ++j) {
      T t[m][m];
      for (int i = 0; i < m; ++i)
        for (int k = 0; k < m; ++k)
          t[i][k] = src[i * P + j * m + k];
      for (int s = 0; s <= d; ++s) {
        for (int k = 0; k < m; ++k) {
          left[j * P + k * m + s] = t[0][k];
          right[j * P + k * m + d - s] = t[d - s][k];
        }
        for (int i = 0; i < d - s; ++i)
          for (int k = 0; k < m; ++k)
            t[i][k] = (t[i][k] + t[i + 1][k]) >> 1;
      }
    }
  }
  template <class T>
  static void certify(const Box &B, const vector<T> &q, int h) {
    if (!B.ordered())
      return;
    if (monochrome && !B.can_be_monochrome())
      return;
    auto [glo, ghi] = Gram<2>(B).bounds();
    if (ghi < 0)
      return;
    T lo = q.front(), hi = lo;
    for (T v : q) {
      lo = std::min(lo, v);
      hi = std::max(hi, v);
    }
    if (lo >= 0)
      return;
    if constexpr (sizeof(T) > sizeof(L)) {
      if (lo > -(I(1) << 62) && hi < (I(1) << 62)) {
        certify(B, vector<L>(q.begin(), q.end()), h);
        return;
      }
    } else {
      if (glo < 0 && multiplier(B, q, h))
        return;
    }
    int r = h % 3;
    if ((B.b[r] - B.a[r]) % 2 != 0 || (hi < 0 && glo >= 0)) {
      for (int i = 0; i < 3; ++i)
        std::cerr << B.a[i] << " " << B.b[i] << " ";
      std::cerr << "scale " << E << " depth " << h << "\n";
      fail("control bound not proved");
    }
    L mid = (B.a[r] + B.b[r]) >> 1;
    Box A = B, C = B;
    A.b[r] = C.a[r] = mid;
    vector<T> left(N), right(N);
    subdivide(q, left, right);
    certify(A, left, h + 1);
    certify(C, right, h + 1);
  }
  static void run() {
    vector<I> v(N);
    for (auto &z : v) {
      std::string s;
      if (!(std::cin >> s))
        fail("input");
      size_t j = (s[0] == '-');
      if (j == s.size())
        fail("empty value");
      I a = 0;
      for (; j < s.size(); ++j) {
        if (s[j] < '0' || s[j] > '9')
          fail("integer");
        a = 10 * a + (s[j] - '0');
        if (a >= (I(1) << 123))
          fail("range");
      }
      z = (s[0] == '-' ? -a : a);
    }
    std::string extra;
    if (std::cin >> extra)
      fail("trailing input");
    certify(Box{{-E, -E, -E}, {E / 2, E / 2, E / 2}}, v, 0);
    std::cout << (monochrome ? "Monochromatic triples" : "Full Gram domain")
              << " verified\n";
  }
};
int main(int argc, char **argv) {
  static_assert(((-3) >> 1) == -2);
  if (argc == 2 && std::string(argv[1]) == "same")
    monochrome = true;
  else if (argc != 1)
    fail("arguments");
  int d = 0;
  std::cin >> d;
  if (d == 24)
    Proof<24>::run();
  else if (d == 26)
    Proof<26>::run();
  else
    fail("degree");
}
