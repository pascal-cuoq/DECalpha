/* An order book in C++, its price levels the keys of a std::map: bids
   are laddered three ticks of 0.01 under each quote, and levels that
   meet must merge. In decimal, 1.13 - 3 ticks is the quoted 1.10; in
   binary it is not, and the double book shows two levels at 1.10. */
#include <cstdio>
#include <cstdlib>
#include <map>
#include "dec-alpha.h"

struct Price { da v; };
Price operator-(Price a, Price b) { return {da_sub(a.v, b.v)}; }
Price operator*(Price a, long n) { return {da_mul_int64(a.v, n, 0)}; }
bool operator<(Price a, Price b) { return da_total_order(a.v, b.v) < 0; }

Price parse(const char *s, Price) { return {strtoda(s, nullptr)}; }
double parse(const char *s, double) { return std::strtod(s, nullptr); }
void show(Price p)
{
  char s[DA_STRING_SIZE];
  da_snprintf(s, sizeof s, ".2f", p.v);
  std::printf("%-6s", s);
}
void show(double p) { std::printf("%-6.2f", p); }

template <class P> void book(const char *title, P tick)
{
  std::map<P, long> levels;
  for (const char *q : {"1.13", "1.10", "1.07"}) {
    P quote = parse(q, P());
    levels[quote] += 500;
    for (long k = 1; k <= 3; k++)
      levels[quote - tick * k] += 100;
  }
  std::printf("%s, %zu levels\n", title, levels.size());
  for (const auto &l : levels) {
    show(l.first);
    std::printf("%4ld\n", l.second);
  }
}

int main()
{
  book<Price>("DEC alpha", {DA_R(1, -2)});
  std::printf("\n");
  book<double>("double", 0.01);
}
