/* Sine, cosine and tangent of angles in radians on the kernel of
   da_direct_deg.c, which da_trig.h shares, in two ranges from one code:
   da_sin_medrange, da_cos_medrange and da_tan_medrange for |x| below
   400.32, DECADE_LO 10^-13, the first value of exponent -13, and the
   NaN beyond, the infinities included, and when DA_RAD_FULLRANGE is
   defined, da_sin, da_cos and da_tan for every finite x, which the
   rows of R past the first two serve: the limit is the only
   difference. x = m 10^e, as split() gives it, and Qn as in
   da_direct_deg.c.

   Below 0.07 radian, case S, x needs no reduction: θ = x in Q67 is
   the product of m by 10^e in Q118, from TS, and the polynomials of
   da_direct_deg.c, fitted up to 0.0786, give g = 1 - sin θ/θ and v =
   1 - cos θ. sin x = m (1 - g) 10^e, which keeps the relative
   precision of x, the subnormals and zero included, and cos x =
   1 - v, as in degrees. tan x = m (1 - g) / cos x 10^e, which can
   pass the top of the decade of m: from x = 2.4e-8 on, m tan x / x
   is above 10 DECADE_LO for m at the top. So the quotient is taken
   as (1 - g) / (10 cos x), from 0.1 to 0.10017, whose product by m
   is below DECADE_LO but where m tan x / x passed the top, and
   finish multiplies it by 10 again. Below 4e-11, θ² is under
   1.6e-21, and θ is taken as 0, which makes the results x, 1 and x:
   the terms in θ² are under 1e-4 unit in the last place.

   The errors of case S are, with those of the polynomials, the
   truncation of g to Q64, below 2^-64 of the result, for the sine,
   and for the tangent those of 1 - g and of 10 cos x to Q63 and
   Q60 and of their quotient to Q67, within 1.7 2^-63 of it
   together.

   From 0.07 on, the reduction, in binary quarter turns: x 2/pi is m
   R_e modulo 4, R_e = 2/pi 10^e mod 4. A row of R holds R_e' for
   two exponents, e = e' + j, e' odd and j 0 or 1, as round(R_e'
   2^190) in three words, within 2^-191 of R_e'. The products by m' =
   8 m 10^j, below 2^61.48, of the three words are exact, each in 128
   bits, and their sum at its units, carries included, is x 2/pi in
   units of 2^-193 quarter turn. Its low word is left out, with the
   low word of the third product: what is computed is x 2/pi in
   units of 2^-129 quarter turn, truncated. The multiples of 4
   quarter turns are above its 131 bits, the quarter turns q are its
   bits 129 and 130, and the fraction under them, read as signed
   from bit 128, is r, folded to the nearest multiple, q being then
   one more for r negative. Its one's complement when negative gives
   |r| = t 2^-65 + l 2^-129 quarter turn, one unit below at most
   whatever the sign. m' R_e' 2^-193 is within 1.139e-38 degree of x
   in degrees, and the unit of l is 1.323e-37 degree: 1.437e-37 in
   all, and |r| is at most 45 degrees. The closest approach of a
   normal x of 0.07 or more to a multiple of 90 degrees, 1.8253e-17
   degree, at x = 34313236956574075e80, makes t 7 at least. q mod 4
   and the sign of r give the folds of da_trig.h.

   From 4.0032 degrees on, TH, case T, |r| goes to the table path of
   da_trig.h in units of 2^-8 femtodegrees, rounded to nearest, (t
   2^64 + l) Q8 2^-128: an error of 3.4e-20 radian at most, 0.0034
   unit in the last place of the sine and 0.004 of the tangent, the
   truncations being under 2^-63 unit.

   Below 4.0032 degrees, case N, r keeps its relative precision: it is
   A 2^-129 10^-k quarter turn, A = (t 2^64 + l) 10^k, k being the
   digits that t, of w bits, leaves free below 2^64, floor((64 - w)
   log10(2)), from 0 to 18. A is 2^123.68 or more, and scaled by 10
   once at most, it is 2^124.68 or more: its high word M, at least
   2^60.68, carries it, centred by half a unit. The unit of l, 2^-64 /
   t of r, is 0.0022 / t unit in the last place of the sine, the
   tangent and the cotangent at most: 0.00031 at the closest approach.
   The unit 2^-129, rather than 2^-128, puts the sine of r, M 2^-64
   pi/4 10^-k, between 0.785 and 7.85 10^(15-k) (1 - g): the half unit
   of M is 0.0021 unit in the last place of the sine and of the
   tangent at most, and 0.0035 of the cotangent, against 0.0043 and
   0.0068 with 2^-128. θ = r in Q67 is the product of t by TN, 2 pi in
   Q61, the radians of 2^-65 quarter turn in Q67: without l, it is
   within 8 units of r, which g and the versine make 0.00012 unit in
   the last place of the tangent at most, and less of the others, and
   the cosine needs nothing else of the reduction. sin r = M 2^-64
   pi/4 10^-k (1 - g), the product of M by KS (1 - g) in Q75, KS =
   pi/4 10^16 in Q11 rounded up, truncated; cos r = 1 - v, as in case
   S; tan r is the sine over cos r in Q63, and the cotangent, after a
   fold at an odd multiple of 90 degrees, the inverse of that, with
   the truncation of its 128 bits to 64 and that of the quotient,
   2^-63 and 2^-64 of it. KS rounded up rather than down, 2^-64 of it,
   centres the tangent and the cotangent, whose truncations all leave
   them below.

   The bounds, 0.508 unit in the last place for the sine and the
   cosine and 0.516 for the tangent, are computed as MATH.md tells,
   every truncation being anything from nothing to a unit, and
   t 2^64 + l anything from 1.087 below |r| 2^129 to 0.087 above:
   before rounding, the error is 0.00735 at most, in the table next to
   8.507 degrees, and 0.0151 for the tangent, at the cotangent of
   14.025 degrees, just below 4.0032. Below 4.0032 degrees, it is
   0.0049 for the sine, 0.0089 for the tangent and 0.0143 for the
   cotangent, at 1.431 degrees, just below 40.032. */
#include "da_internal.h"
#include "da_trig.h"

/* Generated by gen_trig.c for da_direct_rad.c: do not edit. */
// 2/pi 10^e mod 4 in Q190, row (e + 17) / 2 for e from -17 to 111
// by 2
static const uint64_t R[][3] = {
  {0x000000000000001d, 0x5be1334254ee2dfa, 0x82d9e5c60f747619},
  {0x0000000000000b77, 0xe3f805e92d09f5db, 0x1d1dc15e097e2197},
#ifdef DA_RAD_FULLRANGE
  {0x0000000000047ad5, 0x0ce24f1597e40997, 0x5f9f88bbb5451ef6},
  {0x0000000001bffb39, 0x0866e46f5513bf21, 0x5a516952cf00180b},
  {0x00000000aefe2247, 0x48313b7d3bb6a907, 0x47cd2458dc096459},
  {0x000000445b4563d8, 0x333b3ceb535a06d8, 0x0c2232b5f3ab32cd},
  {0x00001ab3a71b0074, 0x0323cbec8f2aac64, 0xbd5bcf132edfd811},
  {0x000a6e2d468c2d51, 0x39fba867ecab5759, 0xf7dce37e4f7066a1},
  {0x041309af8ec1b3ba, 0xa64dc89872ee1f24, 0xd248dd5707e816ce},
  {0x976fc893c3aa34e8, 0xf6625b8ce5042a62, 0x247675ff16a8e8a5},
  {0x27aa59b86e7cab00, 0x3e6bc30975a08e56, 0x3e4617a4d9fae072},
  {0x7e8b0c0b28b2cc18, 0x62182fb1f2b799b0, 0x53613c6525ffacac},
  {0x6e50b45be5d7b986, 0x5172a182cfb808e0, 0x91fb9782d7df7316},
  {0x178673e5c8447877, 0xd0c7171923e377b9, 0x06472f1c5348f467},
  {0x308545c23abf0ecd, 0x8dc505d204dac446, 0x73ce6710887f781e},
  {0xf40f3fdef2a1c84b, 0x60f64609e574ab85, 0x3ca0427551caeba0},
  {0x55f4f316c7323d71, 0xe0335bdda193000b, 0xae99f5d3f3440a9c},
  {0x93aef4e5cfa0007b, 0x940fe2931d6c0490, 0x342406cb069424c4},
  {0xb057a9c51a803045, 0xd63481777e31c854, 0x5e12a74e91de5ca6},
  {0xe23e50fe5a12db47, 0xac8292ad4b7240f4, 0xbf495ab0fadc30ff},
  {0x6057a35b2f5da7ff, 0x63014bb178a15f9a, 0xb8a76d21fe0323a8},
  {0xa23bcf9e80959fc2, 0xac8191531f095870, 0x2166a1473939ed82},
  {0x5f5d19ea3a72680b, 0x629cc4781fa68bcd, 0x0c16ffd25aa0c6a8},
  {0x405e1f7ed4b0a472, 0x853cbeec5d0e9c18, 0xb8fbee2b66cd99c5},
  {0x24c44d8b15003cbc, 0x0bba945459b4f9a8, 0x426908f4285010d0},
  {0x5cae4a543417b974, 0x94e1f0f30ab185b9, 0xf1077f5fbf469170},
  {0x341508e45944718a, 0x28421ef02d583ca2, 0x26edc166b790cfda},
  {0x58377932debc59f7, 0xb9d415d1b677af57, 0x34df8c1fb4913120},
  {0x75ab57df019324c4, 0x96d885eb46c07e10, 0xa752bc6288b7305f},
  {0xf6ee531c9d7a5cca, 0xec944fe7a3313e81, 0x5c51967d678ee4f8},
  {0x7518772d83cc3f44, 0x69ef367bbf3c6a88, 0x0fdec8fc73d170e4},
  {0xbd8e8dc77bc8b6b9, 0x61714856b3999d26, 0x3306829d3dd01918},
  {0x0baf61ec5a67606a, 0x104041de280162eb, 0xee8b056c2549cd66},
  {0x908240535061a96e, 0x5919bac7a08aa429, 0x2e4e1e3e90d43bf3},
  {0x72e1208b66262f1a, 0xce0cf5fab6282016, 0x1683d07092e76b1e},
  {0xdff0b673e6ea6678, 0x7d1015ef27ac88a0, 0xcb7d6bf96265d78e},
  {0x7a07454633900710, 0xda48916b7f655ecf, 0x7cfe2d6a6fc83354},
  {0xaad70f6c2442c295, 0x4458cdfdc399090c, 0xd349bd93aa340cac},
  {0xbc02063e2a14024e, 0xb2b0772067c78902, 0x88ce0dae7c54f308},
  {0x70ca70486fd0e6bd, 0xccee88a889f184fd, 0x707d5828912eef41},
  {0x0f13dc4bad9a2224, 0x0d2d61d5e257f2ff, 0xf0f66fd8b6557554},
  {0xe3c20d8fd0355615, 0x25ba378c6a5aebfa, 0x2043b0a73961d4fe},
  {0xf7cd4c2d54d5a042, 0xbcbdb2d98b842db4, 0x9a7101526a373314},
  {0xcc31c1b523729a11, 0xba19dcfa7fa1da8c, 0x542484317d8ff3e5},
  {0xc36faac1d8c42eec, 0xb21a51d9db395ed0, 0xde43a3550c3b4579},
  {0x579eb3b8aca25475, 0x9247f919a2690996, 0xd26bcd38c727232a},
  {0x39fe34236f68fded, 0x241d4e037107beea, 0x321c2a2dcb49bc6f},
  {0xa74c5dd7850330a2, 0x1b7279582706937b, 0x930079e368cd9b60},
  {0x59d4a82ff53eff52, 0xb8b7666f3e919c45, 0x6c2f9cd4f050b192},
  {0x1711b2bbcc9bbc50, 0x27a4037470e10b1e, 0x4299432ddf855d22},
  {0x02e9d15becd58f4f, 0x7c11597c17e857d2, 0x03de3deb50186164},
  {0x2355c7e8836bfb0c, 0x76c6f47956c24e09, 0x82d02feb49860b15},
  {0xcd8216d3562e10de, 0x65b77f65e3e67bb7, 0x1952b7e8b85c541c},
  {0x46d0ea8da9fe96df, 0xbbadc3cd06085385, 0xe44fd6e80410db03},
  {0xa99b9f566772ef65, 0x4fe07c165b40a04d, 0x2f2ff2a196958d19},
  {0x40ca3dc068e58393, 0x33b078bba53e9e26, 0x6ebac71ed26b1da8},
  {0x4f001f28f9a76580, 0x30ef294c8c75c703, 0x40f5c80a31d795b9},
  {0xdc0c2c018563a613, 0x1d6c21e6de01bd45, 0x600223fb78367c58},
  {0xf4c130981aecdf77, 0x7e3d3e2eb8adef19, 0x80d60e3af548927f},
  {0x9b76fb6a84874aad, 0x4fec4a4023f165f6, 0x539d8f07d059398e},
  {0xba7a359bc4d92bb3, 0x384d010e0a4bd438, 0xa98bdf0d62da7ba2},
  {0xd7bcf0d8e4d51201, 0xfe14697c059ee622, 0x3aa3213a9d584b3f},
  {0x45ce14b9633b08c7, 0x3ff934723211e55e, 0xe7b8fae5767d6496},
  {0x4480186ac30f6dd4, 0xfd587c9b8efd9912, 0x844201a248fb4ab1},
  {0xc20989b43206e732, 0xf690acc3db0fcb3b, 0xa9c8a36482292d4b},
#endif
};

// 10^(-17-j), Q118: case S, x below 0.07 radian
static const uint64_t TS[10] = {
  UINT64_C(3323069989462289682),
  UINT64_C(332306998946228968),
  UINT64_C(33230699894622897),
  UINT64_C(3323069989462290),
  UINT64_C(332306998946229),
  UINT64_C(33230699894623),
  UINT64_C(3323069989462),
  UINT64_C(332306998946),
  UINT64_C(33230699895),
  UINT64_C(3323069989),
};

#define TN UINT64_C(14488038916154245685) // 2 pi, Q61
#define KS UINT64_C(16084954386379741381) // pi/4 10^16, Q11, up
// 4.0032 degrees in Q65 quarter turns, up
#define TH UINT64_C(1641022217018414977)

// a quarter turn in units of 2^-8 femtodegree, 90 10^15 2^8, halved
#define Q8 (9 * E16 << 7)

/* The fold bits of da_trig.h for x = 90 q + r, at nibble q mod 4 +
   4 sr, sr being the sign of r:

     q mod 4    r >= 0    r < 0
        0          0        4
        1          3        1
        2          6        2
        3          5        7 */
#define FOLDS 0x72145630

/* The op of dx, SIN, COS or TAN, in radians, for |dx| below limit,
   the NaN for the larger ones and the infinities, and dx itself for
   a NaN: limit is the representation of the infinity for the full
   range. Every case ends with n and exp such that the result is n
   2^-64 10^(exp-142) before rounding, and with the folds of the
   reduction, which give the sign of the result as in da_direct_deg.c. */
static da radians(da dx, int op, uint64_t limit) {
  uint64_t x = dx.r, pos = x & ~SIGN_MASK;
  if (pos >= limit)
    return pos > DA_R_INFINITY ? dx : (da){DA_R_NAN};
  // By Lindemann's theorem, the sine, the cosine and the tangent of
  // a nonzero rational number are irrational.
  INEXACT(pos != 0);
  uint64_t m;
  int e = split(pos, &m), folds = 0, exp = e + 142;
  ulll n;
  if (pos < DA_R(7, -2)) { // case S, zero and the subnormals included
    int j = -17 - e; // e is -17 at most
    uint64_t th = j < 10 ? (ulll)m * TS[j] >> 51 : 0; // x, Q67
    uint64_t u = (ulll)th * th >> 64;
    uint64_t gu = op != COS ? g(u) : 0, v = op != SIN ? versine(u) : 0;
    if (op == SIN) {
      n = ((ulll)m << 64) - (ulll)m * (gu >> 9);
    } else if (op == COS) {
      n = ((ulll)E16 << 64) - ((ulll)v * E16 >> 8);
      exp = 126;
    } else {
      // 1 - g in Q63, and 10 cos x in Q60
      uint64_t k = HALF - (gu >> 10), c = HALF - (v >> 9);
      c += c >> 2;
      // tan x / (10 x), Q67
#ifdef X86_64_DIVQ
      // k, at most 2^63, is below c, 1.2469 2^63 at least, so the
      // quotient, below 0.8014 2^64, fits: one divq replaces the
      // call to __udivti3
      uint64_t rem;
      X86_64_DIVQ(k, rem, k, 0, c);
#else
      k = ((ulll)k << 64) / c;
#endif
      n = (ulll)m * k >> 3;
      exp++;
    }
  } else {
    // x 2/pi mod 4 is m' R_e', m' = 8 m 10^j, in units of 2^-193
    // quarter turn: the sum of the three products at their units,
    // the carries included, without its low word
    const uint64_t *w = R[(e + 17) >> 1];
    uint64_t m8 = m << 3;
    if (~e & 1) m8 *= 10; // e' = e - 1
    ulll p0 = (ulll)m8 * w[0], p1 = (ulll)m8 * w[1];
    uint64_t l = (uint64_t)p1 + (uint64_t)((ulll)m8 * w[2] >> 64);
    ulll H = p0 + (p1 >> 64) + (l < (uint64_t)p1);
    // the quarter turns above 2^193, r of sign sr at 2^192 and under,
    // and |r| = t 2^-65 + l 2^-129, truncated, one unit below when r
    // is negative
    uint64_t sr = (uint64_t)(H >> 64) & 1, q = (uint64_t)(H >> 65) + sr;
    uint64_t t = (uint64_t)H ^ -sr;
    l ^= -sr;
    folds = FOLDS >> ((q & 3 | sr << 2) << 2) & 15;
    if (t >= TH) {
      // case T: |r| in 2^-8 femtodegrees, rounded, (t 2^64 + l) Q8
      // 2^-128
      ulll c = (ulll)t * Q8 + ((ulll)l * Q8 >> 64);
      uint64_t n8 = (uint64_t)((c + HALF) >> 64);
      ulll n2;
      int exp2;
      trig_table(n8, (op ^ folds) & 1, op, &n, &exp, &n2, &exp2);
    } else {
      // case N: r in radians, Q67, below 2^63.16, is t 2 pi, the
      // radians of t 2^-65 quarter turn, within 8 units
      uint64_t th = (ulll)t * TN >> 61;
      uint64_t u = (ulll)th * th >> 64;
      int co = (op ^ folds) & 1, tangent = op == TAN;
      uint64_t gu = tangent | !co ? g(u) : 0;
      uint64_t v = tangent | co ? versine(u) : 0;
      if (co > tangent) { // the cosine
        n = ((ulll)E16 << 64) - ((ulll)v * E16 >> 8);
        exp = 126;
      } else {
        // t, from 7 to 2^60.51, leaves k digits free, 0 to 18, and
        // A, from 2^124.68 to 2^128 after one more scaling at most,
        // has k from 0 to 19, M its high word
        int k = (64 - bit_width(t)) * 1233 >> 12;
        ulll A = ((ulll)t << 64 | l) * da_powers[k];
        if (A <= ~(ulll)0 / 10) {
          A *= 10;
          k++;
        }
        uint64_t M = A >> 64;
        // pi/4 10^16 (1 - g), Q11, or over cos r for the tangent
        uint64_t ks = KS - ((ulll)KS * gu >> 73);
        if (tangent) {
#ifdef X86_64_DIVQ
          // ks >> 1 is below the divisor, cos r in Q63, so the
          // quotient, below 1.6124e19, fits: one divq replaces the
          // call to __udivti3
          uint64_t rem;
          X86_64_DIVQ(ks, rem, ks >> 1, ks << 63, HALF - (v >> 9));
#else
          ks = ((ulll)ks << 63) / (HALF - (v >> 9));
#endif
        }
        // the sine or the tangent, M 2^-64 pi/4 10^16 (1 - g), or
        // over cos r, in Q75 at 10^-k, the half unit of M centring
        // the word dropped
        n = (ulll)M * ks + (ks >> 1);
        exp = 126 - k;
        if (co) {
          // the cotangent, 2^75 10^(k+16) / n: n, 2^124.47 at
          // least, is B 2^sB, B from 2^63 to 2^64 truncated, and
          // 10^30 2^28 / B in Q14 is the quotient times 10^30.
          // No X86_64_DIVQ: it takes 65 bits, and a split into two
          // divq is what __udivti3 does.
          int sB = bit_width((uint64_t)(n >> 64));
          uint64_t B = (uint64_t)(n >> sB);
          n = (ulll)E15Q14 * E15Q14 / B << (111 - sB);
          exp = 128 + k;
        } else {
          n >>= 11;
        }
      }
    }
  }
  return finish(n, exp, trig_sign(op, folds, 1, x != pos));
}

// the limit of the medium range, 400.32
#define MED DA_R(DA_DECADE_LO, -13)

da da_sin_medrange(da x) {
  return radians(x, SIN, MED);
}

da da_cos_medrange(da x) {
  return radians(x, COS, MED);
}

da da_tan_medrange(da x) {
  return radians(x, TAN, MED);
}

#ifdef DA_RAD_FULLRANGE
da da_sin(da x) {
  return radians(x, SIN, DA_R_INFINITY);
}

da da_cos(da x) {
  return radians(x, COS, DA_R_INFINITY);
}

da da_tan(da x) {
  return radians(x, TAN, DA_R_INFINITY);
}
#endif
