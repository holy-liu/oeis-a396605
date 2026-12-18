import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Two conjectures on OEIS A396605
Pierre Colmant, Recherches sur les suites d'entiers, Chapter 1,
Conjectures 1.18 and 1.25 (Zenodo 24661515).
The definitions use only natural numbers, including for absolute differences.
-/

namespace Colmant

open Finset

def weight (d : ℕ) : ℕ := d * d.totient
def gap (n d : ℕ) : ℕ := (n - weight d) + (weight d - n)
def divs (n : ℕ) := n.divisors.erase 1

def a (n : ℕ) : ℕ :=
  if h : (divs n).Nonempty then (divs n).inf' h (gap n) else 0

lemma memDivs {n d : ℕ} (hn : 2 ≤ n) :
    d ∈ divs n ↔ 1 < d ∧ d ∣ n := by
  rw [divs, mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨h1, hd, hn'⟩
    have h := Nat.pos_of_dvd_of_pos hd (by omega : 0 < n)
    exact ⟨by omega, hd⟩
  · rintro ⟨h, hd⟩
    exact ⟨by omega, hd, by omega⟩

lemma nonempty {n : ℕ} (hn : 2 ≤ n) : (divs n).Nonempty :=
  ⟨n, (memDivs hn).mpr ⟨hn, dvd_refl _⟩⟩

lemma attain {n : ℕ} (hn : 2 ≤ n) :
    ∃ d : ℕ, 1 < d ∧ d ∣ n ∧ a n = gap n d := by
  obtain ⟨d, hd, h⟩ := exists_mem_eq_inf' (nonempty hn) (gap n)
  obtain ⟨h1, hdv⟩ := (memDivs hn).mp hd
  exact ⟨d, h1, hdv, by rw [a, dif_pos (nonempty hn), h]⟩

lemma upper {n d : ℕ} (hn : 2 ≤ n) (h1 : 1 < d) (hd : d ∣ n) :
    a n ≤ gap n d := by
  rw [a, dif_pos (nonempty hn)]
  exact inf'_le (gap n) ((memDivs hn).mpr ⟨h1, hd⟩)

lemma gapDvd {n d : ℕ} (hd : d ∣ n) : d ∣ gap n d := by
  have hw : d ∣ weight d := dvd_mul_right _ _
  exact dvd_add (Nat.dvd_sub hd hw) (Nat.dvd_sub hw hd)

lemma weight_le (d : ℕ) : weight d ≤ d * d :=
  Nat.mul_le_mul_left _ (Nat.totient_le d)

lemma weight_prime {q : ℕ} (hq : q.Prime) : weight q = q * (q - 1) := by
  rw [weight, Nat.totient_prime hq]

lemma weight_mul (m n : ℕ) : weight m * weight n ≤ weight (m*n) := by
  unfold weight
  calc
    _ = (m*n)*(m.totient*n.totient) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.totient_super_multiplicative m n)

lemma prime_increase {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hlt : q < r) :
    weight q < weight r := by
  rw [weight_prime hq, weight_prime hr]
  have := hq.two_le
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (by omega))
    (Nat.mul_le_mul_left _ (by omega))

lemma big_multiple {q b : ℕ} (hq : q.Prime) (hb : 1 < b) :
    weight q < weight (q*b) := by
  have hw : 1 < weight b :=
    lt_of_lt_of_le hb (Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr (by omega)))
  have hp : 0 < weight q := Nat.mul_pos hq.pos (Nat.totient_pos.mpr hq.pos)
  exact lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hw hp) (weight_mul q b)

lemma factor {s : ℕ} (hs : 1 < s) (hc : ¬ s.Prime) :
    ∃ p t : ℕ, p.Prime ∧ p ≤ t ∧ s = p*t ∧ p = s.minFac := by
  obtain ⟨t, ht⟩ := Nat.minFac_dvd s
  have hp := Nat.minFac_prime (by omega : s ≠ 1)
  have h := Nat.minFac_sq_le_self (by omega : 0 < s) hc
  rw [sq] at h
  exact ⟨_, t, hp, Nat.le_of_mul_le_mul_left (h.trans_eq ht) hp.pos, ht, rfl⟩

/-- Membership in the band is expressed without truncated subtraction. -/
def band (q n : ℕ) : Prop := 2 ≤ n ∧ a n + q*(q-1) = n

lemma band_dvd {q n : ℕ} (hq : q.Prime) (h : band q n) : q ∣ n := by
  obtain ⟨d, hd, hdv, he⟩ := attain h.1
  have eq := h.2
  rw [he] at eq
  have dc : d ∣ q*(q-1) := by
    have hz : n - gap n d = q*(q-1) := by omega
    rw [← hz]
    exact Nat.dvd_sub hdv (gapDvd hdv)
  by_contra hqn
  have co := (hq.coprime_iff_not_dvd.mpr (fun hqd => hqn (dvd_trans hqd hdv))).symm
  have hq2 := hq.two_le
  have dl := Nat.le_of_dvd (by omega : 0 < q-1) (co.dvd_of_dvd_mul_left dc)
  have small : weight d < q*(q-1) :=
    lt_of_le_of_lt ((weight_le d).trans (Nat.mul_le_mul_left d dl))
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  unfold gap at eq
  omega

lemma forbid {q n d : ℕ} (hq : q.Prime) (h : band q n) (hd : 1 < d)
    (hdv : d ∣ n) (hlo : weight q < weight d) (hhi : weight d + weight q < 2*n) :
    False := by
  have he := h.2
  rw [← weight_prime hq] at he
  have hu := upper h.1 hd hdv
  unfold gap at hu
  omega

lemma forbid_sq {q n d : ℕ} (hq : q.Prime) (h : band q n) (hd : 1 < d)
    (hdv : d ∣ n) (hlo : weight q < weight d) (hhi : d*d ≤ n) : False := by
  have hw := (weight_le d).trans hhi
  exact forbid hq h hd hdv hlo (by omega)

lemma small_factor {n q p t : ℕ} (hq : q.Prime) (h : band q n) (hc : q^3 < n)
    (hp : p.Prime) (he : n = q*(p*t)) (hs : p*p < 2*q) : False := by
  have hq2 := hq.two_le
  have dh : 1 < q*p := by nlinarith [hp.two_le]
  have dv : q*p ∣ n := ⟨t, by rw [he, Nat.mul_assoc]⟩
  apply forbid hq h dh dv (big_multiple hq hp.one_lt)
  calc
    _ ≤ (q*p)*(q*p) + q*q := Nat.add_le_add (weight_le _) (weight_le _)
    _ = q*q*(p*p+1) := by ring
    _ ≤ q*q*(2*q) := Nat.mul_le_mul_left _ hs
    _ = 2*q^3 := by ring
    _ < _ := by omega

lemma two_factors {n q p t : ℕ} (hq : q.Prime) (h : band q n)
    (hp : p.Prime) (ht : t.Prime) (hqt : q < t) (he : n = q*(p*t)) : False := by
  have dh : 1 < q*p := by nlinarith [hp.two_le, hq.two_le]
  have hn : n = (q*p)*t := by rw [he, Nat.mul_assoc]
  rcases le_total t (q*p) with h1|h1
  · apply forbid_sq hq h ht.one_lt ⟨q*p, by rw [hn, Nat.mul_comm t]⟩
      (prime_increase hq ht hqt)
    exact (Nat.mul_le_mul_right _ h1).trans_eq hn.symm
  · exact forbid_sq hq h dh ⟨t, hn⟩ (big_multiple hq hp.one_lt)
      ((Nat.mul_le_mul_left _ h1).trans_eq hn.symm)

lemma three_factors {n q p r u : ℕ} (hq : q.Prime) (h : band q n)
    (hp : p.Prime) (hr : r.Prime) (hpq : p ≤ q) (hpr : p ≤ r) (hru : r ≤ u)
    (he : n = q*(p*(r*u))) (hs : 2*q ≤ p*p) : False := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have lw : q ≤ weight p := by
    rw [weight_prime hp]
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have rw' : q ≤ weight r := by
    rw [weight_prime hp] at lw
    rw [weight_prime hr]
    exact lw.trans (Nat.mul_le_mul hpr (by omega))
  have lo : weight q < weight (p*r) := by
    calc
      _ = q*(q-1) := weight_prime hq
      _ < q*q := Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      _ ≤ weight p * weight r := Nat.mul_le_mul lw rw'
      _ ≤ _ := weight_mul p r
  have hn : n = (p*r)*(q*u) := by rw [he]; ring
  exact forbid_sq hq h (by nlinarith) ⟨q*u, hn⟩ lo
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul hpq hru)).trans_eq hn.symm)

/-- Colmant 1.18. Every member above the cutoff is q times a prime. -/
theorem conjecture_1_18 {q n : ℕ} (hq : q.Prime) (h : band q n) (hc : q^3 < n) :
    ∃ r : ℕ, r.Prime ∧ n = q*r := by
  obtain ⟨s, he⟩ := band_dvd hq h
  have hq2 := hq.two_le
  have hss : q*q < s := Nat.lt_of_mul_lt_mul_left (by
    calc
      q*(q*q) = q^3 := by ring
      _ < n := hc
      _ = q*s := he)
  by_cases hsp : s.Prime
  · exact ⟨s, hsp, he⟩
  exfalso
  obtain ⟨p,t,hp,hpt,hs,hmin⟩ := factor (by nlinarith : 1 < s) hsp
  rw [hs] at he hss
  have hp2 := hp.two_le
  by_cases hpq : q < p
  · apply forbid_sq hq h hp.one_lt ⟨q*t, by rw [he]; ring⟩ (prime_increase hq hp hpq)
    exact (Nat.mul_le_mul_left _ hpt).trans
      ((Nat.le_mul_of_pos_left _ hq.pos).trans_eq he.symm)
  have htq : q < t := by
    by_contra! hle
    exact (Nat.not_le.mpr hss) (Nat.mul_le_mul (by omega) hle)
  by_cases htp : t.Prime
  · exact two_factors hq h hp htp htq he
  by_cases hsmall : p*p < 2*q
  · exact small_factor hq h hc hp he hsmall
  obtain ⟨r,u,hr,hru,htu,_⟩ := factor (by omega : 1 < t) htp
  have hpr : p ≤ r := by
    rw [hmin]
    exact Nat.minFac_le_of_dvd hr.two_le ⟨p*u, by rw [hs, htu]; ring⟩
  rw [htu] at he
  exact three_factors hq h hp hr (by omega) hpr hru he (by omega)

theorem exceptions_finite {q : ℕ} (hq : q.Prime) :
    {n | band q n ∧ ¬ ∃ r : ℕ, r.Prime ∧ n = q*r}.Finite := by
  apply (Set.finite_Iic (q^3)).subset
  intro n hn
  exact le_of_not_gt fun h => hn.2 (conjecture_1_18 hq hn.1 h)

/-- The cubic threshold is optimal for every odd prime. -/
theorem cubic_sharp {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) :
    band q (q^3) ∧ ¬ ∃ r : ℕ, r.Prime ∧ q^3 = q*r := by
  have hq2 : 2 ≤ q^2 := by nlinarith
  have hlt : q^2 ≤ q^3 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ hq.pos
  have hn := hq2.trans hlt
  have hle : weight q ≤ q^3 := (weight_le q).trans (by rwa [← sq])
  have hv : q ∣ q^3 := ⟨q^2, by ring⟩
  have hu := upper hn hq.one_lt hv
  unfold gap at hu
  constructor
  · refine ⟨hn, ?_⟩
    rw [← weight_prime hq]
    obtain ⟨d, hd, hdv, he⟩ := attain hn
    obtain ⟨k,hk,hdk⟩ := (Nat.dvd_prime_pow hq).mp hdv
    have big : 2*q^3 ≤ weight (q^2) := by
      rw [weight, Nat.totient_prime_pow_succ hq 1, pow_one]
      calc
        _ = q^2 * (q*2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    by_cases h : 2 ≤ k
    · have dv : q^2 ∣ d := by rw [hdk]; exact pow_dvd_pow q h
      have hw : weight (q^2) ≤ weight d := by
        have hpo := Nat.totient_pos.mpr (by omega : 0 < d)
        exact Nat.mul_le_mul (Nat.le_of_dvd (by omega) dv)
          (Nat.le_of_dvd hpo (Nat.totient_dvd_of_dvd dv))
      unfold gap at he
      omega
    · have hk1 : k = 1 := by
        by_contra hne
        rw [show k = 0 by omega, pow_zero] at hdk
        omega
      rw [hk1, pow_one] at hdk
      rw [hdk] at he
      unfold gap at he
      omega
  · rintro ⟨r,hr,he⟩
    have hrq : r = q^2 := Nat.eq_of_mul_eq_mul_left hq.pos (by rw [← he]; ring)
    rw [hrq] at hr
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) hr

/-! ## Preimages of a positive value -/

def fiber (v : ℕ) := {n : ℕ | 2 ≤ n ∧ a n = v}

def candidates (v : ℕ) : Finset ℕ :=
  ((divs v).image fun d => weight d + v) ∪
  (((divs v).filter fun d => v < weight d).image fun d => weight d - v)

lemma fiber_subset {v : ℕ} (hv : 2 ≤ v) :
    fiber v ⊆ (candidates v : Set ℕ) := by
  rintro n ⟨hn, ha⟩
  obtain ⟨d, hd, hdv, he⟩ := attain hn
  have hd' : d ∈ divs v := (memDivs hv).mpr
    ⟨hd, by rw [← ha, he]; exact gapDvd hdv⟩
  rw [ha] at he
  unfold gap at he
  change n ∈ candidates v
  rw [candidates, mem_union]
  by_cases h : weight d ≤ n
  · exact Or.inl (mem_image.mpr ⟨d, hd', by omega⟩)
  · exact Or.inr (mem_image.mpr ⟨d, mem_filter.mpr ⟨hd', by omega⟩, by omega⟩)

lemma fiber_finite {v : ℕ} (hv : 2 ≤ v) : (fiber v).Finite :=
  (candidates v).finite_toSet.subset (fiber_subset hv)

/-- Only the divisors of weight strictly larger than v give a second candidate. -/
theorem refined_bound {v : ℕ} (hv : 2 ≤ v) :
    (fiber v).ncard ≤ (divs v).card + ((divs v).filter fun d => v < weight d).card := by
  calc
    _ ≤ (candidates v : Set ℕ).ncard := Set.ncard_le_ncard (fiber_subset hv)
    _ = (candidates v).card := Set.ncard_coe_finset _
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma count_divs {v : ℕ} (hv : 2 ≤ v) : (divs v).card = v.divisors.card - 1 :=
  card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩)

theorem original_bound {v : ℕ} (hv : 2 ≤ v) :
    (fiber v).ncard ≤ 2*(v.divisors.card - 1) := by
  have hb := (refined_bound hv).trans
    (Nat.add_le_add_left (card_filter_le _ _) (divs v).card)
  rw [← count_divs hv]
  omega

lemma strict_bound {v d : ℕ} (hv : 2 ≤ v) (hd : d ∈ divs v) (hl : weight d ≤ v) :
    (fiber v).ncard < 2*(v.divisors.card - 1) := by
  have sub : ((divs v).filter fun i => v < weight i) ⊂ divs v := by
    refine ⟨filter_subset _ _, fun H => ?_⟩
    exact (not_lt.mpr hl) (mem_filter.mp (H hd)).2
  have hs := card_lt_card sub
  have hb := refined_bound hv
  rw [← count_divs hv]
  omega

lemma strict_composite {v : ℕ} (hv : 2 ≤ v) (hp : ¬ v.Prime) :
    (fiber v).ncard < 2*(v.divisors.card - 1) := by
  have h := Nat.minFac_prime (by omega : v ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < v) hp
  rw [sq] at hs
  exact strict_bound hv ((memDivs hv).mpr ⟨h.one_lt, Nat.minFac_dvd v⟩)
    ((weight_le _).trans hs)

/-- The two odd-prime preimages. This also checks the converse used in
    Colmant's Theorem 1.20, independently of that result. -/
lemma prime_witness {q b : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hb : b = q ∨ b = q-2) : q*b ∈ fiber q := by
  have he := weight_prime hq
  rw [Nat.mul_sub, mul_one] at he
  have hn : 2 ≤ q*b := by
    have h1 : 1 ≤ b := by omega
    exact le_trans (by omega : 2 ≤ q) (Nat.le_mul_of_pos_right q h1)
  have eq : gap (q*b) q = q := by
    unfold gap
    rcases hb with h|h
    · rw [h]
      have : q ≤ q*q := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · rw [h, Nat.mul_sub]
      have : 2*q ≤ q*q := by nlinarith
      omega
  refine ⟨hn, le_antisymm ((upper hn hq.one_lt (dvd_mul_right q b)).trans_eq eq) ?_⟩
  obtain ⟨d, hd, hdv, ha⟩ := attain hn
  rw [ha]
  by_cases heq : d = q
  · exact le_of_eq (by rw [heq, eq])
  unfold gap
  by_cases hqd : q ∣ d
  · obtain ⟨u, hu⟩ := hqd
    have hup : 1 < u := by
      by_contra! h
      interval_cases u
      · simp at hu; omega
      · simp at hu; contradiction
    have hu2 : 2 ≤ weight u :=
      le_trans hup (Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr (by omega)))
    have big : q*b + q ≤ weight d := by
      calc
        _ ≤ q*q + q := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
        _ ≤ weight q * 2 := by
          have : 3*q ≤ q*q := by nlinarith
          omega
        _ ≤ weight q * weight u := Nat.mul_le_mul_left _ hu2
        _ ≤ weight d := by rw [hu]; exact weight_mul _ _
    omega
  · have db := (hq.coprime_iff_not_dvd.mpr hqd).symm.dvd_of_dvd_mul_left hdv
    rcases hb with h|h
    · rw [h] at db
      exact False.elim (heq ((hq.dvd_iff_eq (by omega)).mp db).symm)
    have dl := Nat.le_of_dvd (by omega : 0 < b) db
    have dl' := (weight_le d).trans (Nat.mul_le_mul dl dl)
    have big : weight d + q ≤ q*b := by
      have hh : b+2 = q := by omega
      nlinarith
    omega

lemma odd_prime_count {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) :
    (fiber q).ncard = 2*(q.divisors.card - 1) := by
  have sub : ({q*q,q*(q-2)} : Set ℕ) ⊆ fiber q := by
    intro n hn
    rcases (show n = q*q ∨ n = q*(q-2) from hn) with rfl|rfl
    · exact prime_witness hq h3 (Or.inl rfl)
    · exact prime_witness hq h3 (Or.inr rfl)
  have ne : q*q ≠ q*(q-2) :=
    ne_of_gt (Nat.mul_lt_mul_of_pos_left (by omega) hq.pos)
  have low := Set.ncard_le_ncard sub (fiber_finite hq.two_le)
  rw [Set.ncard_pair ne] at low
  refine le_antisymm (original_bound hq.two_le) ?_
  have hne : 1 ≠ q := by omega
  simpa [hq.divisors, hne] using low

/-- Colmant 1.25. The upper bound on the fiber is attained exactly at odd
    primes, for values v ≥ 2. The endpoint v = 1 is addressed separately. -/
theorem conjecture_1_25 {v : ℕ} (hv : 2 ≤ v) :
    (fiber v).ncard = 2*(v.divisors.card - 1) ↔ v.Prime ∧ v ≠ 2 := by
  constructor
  · intro he
    constructor
    · by_contra hn
      exact (strict_composite hv hn).ne he
    · rintro rfl
      have hd : 2 ∈ divs 2 := (memDivs hv).mpr ⟨by decide, dvd_refl _⟩
      exact (strict_bound hv hd (by rw [weight_prime Nat.prime_two])).ne he
  · rintro ⟨hp,hne⟩
    exact odd_prime_count hp (by omega)

lemma one_empty : fiber 1 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro n ⟨hn, ha⟩
  obtain ⟨d, hd, hdv, he⟩ := attain hn
  have dz := gapDvd hdv
  rw [← he, ha] at dz
  have := Nat.eq_one_of_dvd_one dz
  omega

/-- Including 1, equality holds for 1 as well as for all odd primes. -/
theorem equality_all_positive {v : ℕ} (hv : 1 ≤ v) :
    (fiber v).ncard = 2*(v.divisors.card - 1) ↔ v = 1 ∨ (v.Prime ∧ v ≠ 2) := by
  by_cases h : v = 1
  · subst v
    simp [one_empty]
  · rw [conjecture_1_25 (by omega : 2 ≤ v), or_iff_right h]

end Colmant
