import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt

/-!
# The odd primes up to 3000, by a cheap kernel check

`oddP3000` lists the odd primes `≤ 3000`; `mem_oddP3000` is proved by trial division up to
`√3000 < 58` (`primeChk`) and a composite witness for every other number (`compChk`).
-/

namespace ChenRay.Errors

/-- No divisor `2 ≤ d < 60` with `d² ≤ p`. -/
def primeChk (p : ℕ) : Bool := (List.range' 2 58).all fun d => p < d * d || p % d != 0

/-- A divisor `2 ≤ d < n`. -/
def compChk (n : ℕ) : Bool := (List.range' 2 58).any fun d => d < n && n % d == 0

def oddP3000 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999]

lemma prime_of_chk {p : ℕ} (h2 : 2 ≤ p) (hp : p ≤ 3000) (h : primeChk p = true) : p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hm hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.1 hm
  have hm58 : m < 60 := by
    by_contra hc
    have : 60 * 60 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    omega
  unfold primeChk at h
  rw [List.all_eq_true] at h
  have := h m (List.mem_range'_1.2 ⟨hm2, by omega⟩)
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  rcases this with h1 | h1
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

lemma not_prime_of_chk {n : ℕ} (h : compChk n = true) : ¬ n.Prime := by
  unfold compChk at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hd, h1⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  obtain ⟨hdn, hmod⟩ := h1
  have hd2 := (List.mem_range'_1.1 hd).1
  intro hp
  have := (Nat.prime_def_lt.1 hp).2 d hdn (Nat.dvd_of_mod_eq_zero hmod)
  omega

theorem oddP3000_sound : oddP3000.all (fun p => decide (3 ≤ p) && decide (p ≤ 3000) && primeChk p) = true := by
  decide +kernel

theorem oddP3000_complete :
    (List.range' 3 2998).all (fun n => compChk n || oddP3000.contains n) = true := by
  decide +kernel

theorem oddP3000_nodup : oddP3000.Nodup := by decide +kernel

theorem mem_oddP3000 (p : ℕ) : p ∈ oddP3000 ↔ p.Prime ∧ 3 ≤ p ∧ p ≤ 3000 := by
  constructor
  · intro hp
    have h := List.all_eq_true.1 oddP3000_sound p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨prime_of_chk (by omega) h.1.2 h.2, h.1.1, h.1.2⟩
  · rintro ⟨hp, h3, h3000⟩
    have h := List.all_eq_true.1 oddP3000_complete p (List.mem_range'_1.2 ⟨h3, by omega⟩)
    simp only [Bool.or_eq_true, List.contains_iff_mem] at h
    rcases h with h | h
    · exact absurd hp (not_prime_of_chk h)
    · exact h

end ChenRay.Errors
