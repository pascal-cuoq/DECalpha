/* An order book in C++, its price levels the keys of a std::map: bids
   are laddered three ticks of 0.01 under each quote, and levels that
   meet must merge. In decimal, 1.13 - 3 ticks is the quoted 1.10; in
   binary it is not, and the double book shows two levels at 1.10.
   The same template keeps both books, da having the operators and
   the stream output of double. */
#include <iomanip>
#include <iostream>
#include <map>
#include "dec-alpha.hpp"

template <class P>
void book(const char *title, std::initializer_list<P> quotes, P tick)
{
  std::map<P, long> levels;
  for (P quote : quotes) {
    levels[quote] += 500;
    for (int k = 1; k <= 3; k++)
      levels[quote - tick * k] += 100;
  }
  std::cout << title << ", " << levels.size() << " levels\n"
            << std::fixed << std::setprecision(2);
  for (const auto &l : levels)
    std::cout << std::left << std::setw(6) << l.first
              << std::right << std::setw(4) << l.second << '\n';
}

int main()
{
  book("DEC alpha", {1.13_da, 1.10_da, 1.07_da}, 0.01_da);
  std::cout << '\n';
  book("double", {1.13, 1.10, 1.07}, 0.01);
}
