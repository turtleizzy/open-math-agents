module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Basic

namespace ThreeCubesResearch.Fixed260Groups

structure Triple where
  a : ℤ
  b : ℤ
  d : ℤ

private def normal (a b d : ℤ) : Triple :=
  let g : ℤ := (a.natAbs.gcd b.natAbs).gcd d.natAbs
  let h := if d < 0 then -g else g
  ⟨a / h, b / h, d / h⟩

private def neg (P : Triple) : Triple := ⟨P.b, P.a, P.d⟩

private def join (P Q : Triple) : Triple :=
  let α := P.a^2 * Q.a + P.b^2 * Q.b + 17575886 * P.d^2 * Q.d
  let β := Q.a^2 * P.a + Q.b^2 * P.b + 17575886 * Q.d^2 * P.d
  normal (β * P.b - α * Q.b) (β * P.a - α * Q.a) (β * P.d - α * Q.d)

private def double (P : Triple) : Triple :=
  let u := P.a^3
  let v := P.b^3
  normal (-P.b * (2*u+v)) (P.a * (u+2*v)) (P.d * (u-v))

private def origin : Triple := ⟨1,-1,0⟩

private def times (P : Triple) (n : ℕ) : Triple :=
  if n < 2 then (if n == 0 then origin else P) else
    let R := double (times P (n/2))
    if n % 2 == 0 then R else join R P
termination_by n

private def p : Triple := ⟨379537285799, -380147668081, 246795763⟩
private def q : Triple := ⟨1990673378967049, -2072151266446231, 3857441872113⟩

private def row (i : ℕ × ℤ) : Triple :=
  let u := times p i.1
  let v := times q i.2.natAbs
  if i.2 < 0 then join u (neg v) else join u v

private def coeff : List (ℕ × ℤ) := [
  (0,1), (1,0), (1,-40), (1,-39), (1,-38), (1,-36), (1,-32), (1,-30), (1,-26), (1,-24),
  (1,-20), (1,-18), (1,-12), (1,-8), (1,-2), (1,6), (1,10), (1,12), (1,16), (1,24),
  (1,30), (1,34), (5,-36), (5,-24), (5,-22), (5,-6), (5,-4), (5,6), (5,8), (5,32),
  (5,36), (7,-38), (7,-36), (7,-32), (7,-30), (7,-20), (7,-18), (7,-12), (7,-6), (7,-2),
  (7,4), (7,22), (7,24), (7,30), (7,34), (7,40), (11,-40), (11,-34), (11,-30), (11,-18),
  (11,-16), (11,6), (11,24), (11,30), (13,-32), (13,-30), (13,-24), (13,-18), (13,-12), (13,10),
  (13,12), (13,36), (13,40), (17,-36), (17,-10), (17,-6), (17,12), (17,18), (23,-10), (23,-4),
  (23,6), (23,8), (23,26), (23,32), (23,36), (25,-36), (25,-32), (25,6), (25,12), (25,24),
  (25,34), (29,-30), (29,-24), (29,-22), (29,-16), (29,-4), (29,2), (29,6), (29,18), (29,24),
  (29,30), (29,32), (29,38), (31,-8), (31,6), (31,12), (31,30), (31,40), (35,-36), (35,-34),
  (35,-24), (35,-18), (35,18), (35,26), (35,38), (37,-38), (37,-20), (37,-8), (37,-6), (37,12),
  (37,24)
]

private def data := coeff.map row

private def valid (r : Triple) : Bool :=
  decide (r.d > 0 ∧ r.a^3 + r.b^3 + (260*r.d)^3 = 114*r.d^3)

private def check : List Triple → ℕ → Bool
  | [], _ => true
  | r :: rs, a => valid r && Nat.gcd a r.d.natAbs == 1 && check rs (a*r.d.natAbs)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked : check data 1 = true := by decide +kernel

private theorem extract (l : List Triple) (a : ℕ) (h : check l a = true)
    (s : Finset ℕ) (prime : ∀ p ∈ s, Nat.Prime p) (size : s.card < l.length) :
    ∃ r : Triple, valid r = true ∧ a.Coprime r.d.natAbs ∧ ∀ p ∈ s, ¬ p ∣ r.d.natAbs := by
  classical
  induction l generalizing a s with
  | nil => simp at size
  | cons r rs ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨v, cop⟩, tail⟩ := h
    by_cases clear : ∀ p ∈ s, ¬ p ∣ r.d.natAbs
    · exact ⟨r, v, cop, clear⟩
    push Not at clear
    obtain ⟨p, hp, hd⟩ := clear
    have small : (s.erase p).card < rs.length := by
      rw [Finset.card_erase_of_mem hp]
      have := Finset.card_pos.mpr ⟨p, hp⟩
      simp only [List.length_cons] at size
      omega
    obtain ⟨u, vu, before, good⟩ := ih _ tail (s.erase p)
      (fun q hq => prime q (Finset.mem_of_mem_erase hq)) small
    obtain ⟨ca, cr⟩ := Nat.coprime_mul_iff_left.mp before
    refine ⟨u, vu, ca, ?_⟩
    intro q hq
    by_cases eq : q = p
    · subst q
      intro div
      have hh := Nat.dvd_gcd hd div
      rw [show Nat.gcd r.d.natAbs u.d.natAbs = 1 from cr] at hh
      exact (prime p hp).not_dvd_one hh
    · exact good q (Finset.mem_erase.mpr ⟨eq, hq⟩)

/-- The 111 exact rational representations on the fixed fiber clear any 110 designated primes. -/
public theorem avoid (s : Finset ℕ) (prime : ∀ p ∈ s, Nat.Prime p) (size : s.card < 111) :
    ∃ (x y : ℤ) (d : ℕ), 0 < d ∧ x^3+y^3+(260*d : ℤ)^3 = 114*(d : ℤ)^3 ∧
      ∀ p ∈ s, ¬ p ∣ d := by
  have count : data.length = 111 := by simp [data, coeff]
  obtain ⟨r, v, _, good⟩ := extract data 1 checked s prime (count ▸ size)
  simp only [valid, decide_eq_true_eq] at v
  have eq : (r.d.natAbs : ℤ) = r.d := Int.ofNat_natAbs_of_nonneg v.1.le
  exact ⟨r.a, r.b, r.d.natAbs, Int.natAbs_pos.mpr v.1.ne', by simpa [eq] using v.2, good⟩

#print axioms avoid

end ThreeCubesResearch.Fixed260Groups
