import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.Tactic

/-! Exact dyadic cancellation structure (8n → n), explicit four-parameter
integral cancellation by elliptic halving on fixed-total fibers, a sharp 3-adic
obstruction showing fixed-total elliptic doubling can never land at a
denominator coprime to 3 when n ≡ 2 or 7 mod 9, and a local exclusion of any
rational elliptic half for the known denominator-2 point of 114. -/
namespace ThreeCubesResearch.DyadicCancellation
open SumOfThreeCubes

/-- Exact dyadic identity for primitive representations of 8n. -/
theorem dyadic_identity (u d w : ℤ) :
    (4 * d + u) ^ 3 + (4 * d - u) ^ 3 + (2 * w) ^ 3 =
      8 * (w ^ 3 + d * (16 * d ^ 2 + 3 * u ^ 2)) := by ring

private theorem parity_classify (x y z : ℤ) (h : (x ^ 3 + y ^ 3 + z ^ 3) % 2 = 0) :
    (2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z) ∨
    (2 ∣ z ∧ ¬2 ∣ x ∧ ¬2 ∣ y) ∨
    (2 ∣ x ∧ ¬2 ∣ y ∧ ¬2 ∣ z) ∨
    (2 ∣ y ∧ ¬2 ∣ z ∧ ¬2 ∣ x) := by
  have hx : x ^ 3 % 2 = x % 2 := by
    have := Int.emod_two_eq_zero_or_one x
    rcases this with h0 | h1
    · obtain ⟨k, rfl⟩ : 2 ∣ x := Int.dvd_of_emod_eq_zero h0
      have : (2 * k) ^ 3 = 2 * (4 * k ^ 3) := by ring
      omega
    · have : x = 2 * (x / 2) + 1 := by omega
      rw [this]
      have : (2 * (x / 2) + 1) ^ 3 = 2 * (4 * (x / 2) ^ 3 + 6 * (x / 2) ^ 2 + 3 * (x / 2)) + 1 := by ring
      omega
  have hy : y ^ 3 % 2 = y % 2 := by
    have := Int.emod_two_eq_zero_or_one y
    rcases this with h0 | h1
    · obtain ⟨k, rfl⟩ : 2 ∣ y := Int.dvd_of_emod_eq_zero h0
      have : (2 * k) ^ 3 = 2 * (4 * k ^ 3) := by ring
      omega
    · have : y = 2 * (y / 2) + 1 := by omega
      rw [this]
      have : (2 * (y / 2) + 1) ^ 3 = 2 * (4 * (y / 2) ^ 3 + 6 * (y / 2) ^ 2 + 3 * (y / 2)) + 1 := by ring
      omega
  have hz : z ^ 3 % 2 = z % 2 := by
    have := Int.emod_two_eq_zero_or_one z
    rcases this with h0 | h1
    · obtain ⟨k, rfl⟩ : 2 ∣ z := Int.dvd_of_emod_eq_zero h0
      have : (2 * k) ^ 3 = 2 * (4 * k ^ 3) := by ring
      omega
    · have : z = 2 * (z / 2) + 1 := by omega
      rw [this]
      have : (2 * (z / 2) + 1) ^ 3 = 2 * (4 * (z / 2) ^ 3 + 6 * (z / 2) ^ 2 + 3 * (z / 2)) + 1 := by ring
      omega
  have hsum : (x + y + z) % 2 = 0 := by omega
  omega

private theorem normalized_dyadic {n x y z : ℤ} (h : 8 * n = x ^ 3 + y ^ 3 + z ^ 3)
    (hz : 2 ∣ z) (hx : ¬2 ∣ x) (hy : ¬2 ∣ y) :
    ∃ u d w : ℤ, ¬2 ∣ u ∧ n = w ^ 3 + d * (16 * d ^ 2 + 3 * u ^ 2) := by
  obtain ⟨w, rfl⟩ := hz
  have h8 : (8 : ℤ) ∣ (x + y) * (x ^ 2 - x * y + y ^ 2) := by
    refine ⟨n - w ^ 3, ?_⟩
    linear_combination -h
  have hodd : ¬(2 : ℤ) ∣ (x ^ 2 - x * y + y ^ 2) := by
    have hx' : x = 2 * (x / 2) + 1 := by omega
    have hy' : y = 2 * (y / 2) + 1 := by omega
    rw [hx', hy']
    intro hd
    obtain ⟨k, hk⟩ := hd
    have : (2 * (x / 2) + 1) ^ 2 - (2 * (x / 2) + 1) * (2 * (y / 2) + 1) + (2 * (y / 2) + 1) ^ 2 =
        2 * (2 * (x / 2) ^ 2 - 2 * (x / 2) * (y / 2) + 2 * (y / 2) ^ 2 + (x / 2) + (y / 2)) + 1 := by ring
    omega
  have hcop : IsCoprime (8 : ℤ) (x ^ 2 - x * y + y ^ 2) := by
    have h2 : IsCoprime (2 : ℤ) (x ^ 2 - x * y + y ^ 2) :=
      (show Prime (2 : ℤ) by norm_num).coprime_iff_not_dvd.mpr hodd
    simpa [show (2 : ℤ) ^ 3 = 8 by norm_num] using h2.pow_left (m := 3)
  have hdvd8 : (8 : ℤ) ∣ x + y := hcop.dvd_of_dvd_mul_right h8
  obtain ⟨d, hd⟩ := hdvd8
  let u := x - 4 * d
  have hu : ¬2 ∣ u := by dsimp [u]; omega
  have hid := dyadic_identity u d w
  have hx_eq : 4 * d + u = x := by dsimp [u]; ring
  have hy_eq : 4 * d - u = y := by dsimp [u]; omega
  rw [hx_eq, hy_eq] at hid
  exact ⟨u, d, w, hu, by omega⟩

/-- Exact classification of integer representations of 8n: either n itself is a
sum of three cubes, or n = w³ + d(16d² + 3u²) with odd u. -/
theorem mul_eight_iff (n : ℤ) :
    IsSumOfThreeCubes (8 * n) ↔ IsSumOfThreeCubes n ∨
      ∃ u d w : ℤ, ¬2 ∣ u ∧ n = w ^ 3 + d * (16 * d ^ 2 + 3 * u ^ 2) := by
  constructor
  · rintro ⟨x, y, z, h⟩
    rcases parity_classify x y z (by rw [← h]; omega) with ht | ht | ht | ht
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ := ht
      exact Or.inl ⟨a, b, c, by linarith only [h.trans (show (2 * a) ^ 3 + (2 * b) ^ 3 + (2 * c) ^ 3 = 8 * (a ^ 3 + b ^ 3 + c ^ 3) by ring)]⟩
    · exact Or.inr (normalized_dyadic h ht.1 ht.2.1 ht.2.2)
    · exact Or.inr (normalized_dyadic (x := y) (y := z) (z := x) (by linarith) ht.1 ht.2.1 ht.2.2)
    · exact Or.inr (normalized_dyadic (x := z) (y := x) (z := y) (by linarith) ht.1 ht.2.1 ht.2.2)
  · rintro (⟨a, b, c, rfl⟩ | ⟨u, d, w, _, rfl⟩)
    · exact ⟨2 * a, 2 * b, 2 * c, by ring⟩
    · exact ⟨4 * d + u, 4 * d - u, 2 * w, (dyadic_identity u d w).symm⟩

/-- Every prime factor of the primitive dyadic quadratic form 16b² + 3a² (with a
odd and coprime to b) is either 3 or 1 modulo 3. -/
theorem prime_of_dyadic_form {a b : ℤ} (hab : IsCoprime a b) (ha : ¬2 ∣ a)
    {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ 16 * b ^ 2 + 3 * a ^ 2) :
    p = 3 ∨ p % 3 = 1 := by
  by_cases h3 : p = 3
  · exact Or.inl h3
  right
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (16 : ZMod p) * (b : ZMod p) ^ 2 + 3 * (a : ZMod p) ^ 2 = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    push_cast at h
    exact h
  have hp2 : p ≠ 2 := by
    intro e
    subst e
    obtain ⟨k, hk⟩ := hd
    have ha' : a = 2 * (a / 2) + 1 := by omega
    rw [ha'] at hk
    have : 16 * b ^ 2 + 3 * (2 * (a / 2) + 1) ^ 2 =
        2 * (8 * b ^ 2 + 6 * (a / 2) ^ 2 + 6 * (a / 2) + 1) + 1 := by ring
    omega
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd2 : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 hz
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd2)
  have h3nz : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd3 : p ∣ 3 := (CharP.cast_eq_zero_iff (ZMod p) p 3).1 hz
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hd3)
  have hanz : (a : ZMod p) ≠ 0 := by
    intro hza
    rw [hza] at hmod
    have h16 : (16 : ZMod p) ≠ 0 := by
      have : (16 : ZMod p) = (2 : ZMod p) ^ 4 := by norm_num
      rw [this]; exact pow_ne_zero 4 h2nz
    have hzb : (b : ZMod p) = 0 := by
      have : (16 : ZMod p) * (b : ZMod p) ^ 2 = 0 := by linear_combination hmod
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left h16)
    obtain ⟨s, t, hst⟩ := hab
    have he := congrArg (fun m : ℤ => (m : ZMod p)) hst
    push_cast at he
    simp [hza, hzb] at he
  let w : ZMod p := (4 * (b : ZMod p) / (a : ZMod p) - 1) / 2
  have hw : w ^ 2 + w + 1 = 0 := by
    have hsq : (4 * (b : ZMod p) / (a : ZMod p)) ^ 2 = -3 := by
      field_simp [hanz]
      linear_combination hmod
    have hw2 : (2 * w + 1) ^ 2 = -3 := by
      have : 2 * w + 1 = 4 * (b : ZMod p) / (a : ZMod p) := by
        dsimp [w]; field_simp [h2nz]; ring
      rw [this, hsq]
    have h4 : (4 : ZMod p) * (w ^ 2 + w + 1) = 0 := by
      linear_combination hw2
    have h4nz : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
      rw [this]; exact pow_ne_zero 2 h2nz
    exact (mul_eq_zero.mp h4).resolve_left h4nz
  have hcube : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hne : w ≠ 1 := by intro e; rw [e] at hw; exact h3nz (by linear_combination hw)
  have hnz : w ≠ 0 := by intro e; simp [e] at hcube
  have ho := ZMod.orderOf_dvd_card_sub_one hnz
  rw [orderOf_eq_prime hcube hne] at ho
  have := hp.two_le
  omega

/-- Four-parameter family admitting genuine integral dyadic cancellation 8n → n
via elliptic halving on the fixed-total fiber S = 4d + w. -/
theorem dyadic_halving_family (r s B1 C1 : ℤ)
    (hr : ¬2 ∣ r) (hs : ¬2 ∣ s) (hB : ¬2 ∣ B1) (hC : ¬2 ∣ C1) (hsum : 4 ∣ B1 + C1) :
    let v := (r + s) / 2
    let D := -(B1 + C1) / 2
    let B0 := B1 * s ^ 2
    let C0 := C1 * r ^ 2
    let d := D * v ^ 2
    let u := (C0 - B0) / 2
    let w := (B0 + C0 - 8 * d) / 4
    let S := 4 * d + w
    let a := -B1 * r * v
    let b := D * r * s
    let c := -C1 * s * v
    let n := w ^ 3 + d * (16 * d ^ 2 + 3 * u ^ 2)
    ¬2 ∣ u ∧
    (4 * d + u) ^ 3 + (4 * d - u) ^ 3 + (2 * w) ^ 3 = 8 * n ∧
    (S - a) ^ 3 + (S - b) ^ 3 + (S - c) ^ 3 = n ∧
    (S - a) + (S - b) + (S - c) = S ∧
    b * (r + s) ^ 2 = (4 * d) * (r * s) ∧
    (a - b) * s = (b - c) * r := by
  intro v D B0 C0 d u w S a b c n
  have hv : 2 * v = r + s := by dsimp [v]; omega
  have hD : 2 * D = -(B1 + C1) := by dsimp [D]; omega
  have hr2 : r ^ 2 % 4 = 1 := by
    have : r = 2 * (r / 2) + 1 := by omega
    rw [this]; ring_nf; omega
  have hs2 : s ^ 2 % 4 = 1 := by
    have : s = 2 * (s / 2) + 1 := by omega
    rw [this]; ring_nf; omega
  have hB0_mod4 : B0 % 4 = B1 % 4 := by
    dsimp [B0]
    have hsq : s ^ 2 = 4 * (s ^ 2 / 4) + 1 := by omega
    rw [hsq]; ring_nf; omega
  have hC0_mod4 : C0 % 4 = C1 % 4 := by
    dsimp [C0]
    have hsq : r ^ 2 = 4 * (r ^ 2 / 4) + 1 := by omega
    rw [hsq]; ring_nf; omega
  have hu2 : 2 * u = C0 - B0 := by dsimp [u]; omega
  have hw4 : 4 * w = B0 + C0 - 8 * d := by dsimp [w]; omega
  have hodd_u : ¬2 ∣ u := by omega
  have eq1 : 4 * S = B0 + C0 + 8 * d := by dsimp [S]; omega
  have eq2 : a + b + c = 2 * S := by
    have : 2 * (a + b + c) = 4 * S := by
      dsimp only [a, b, c, d, B0, C0] at eq1 ⊢
      linear_combination -eq1 - (r ^ 2 + r * s + s ^ 2) * hD
        - (B1 * r + C1 * s + 2 * D * (r + s + 2 * v)) * hv
    omega
  refine ⟨hodd_u, dyadic_identity u d w, ?_, ?_, ?_, ?_⟩
  · have eq3 : 3 * a * b * c = S ^ 3 - n := by
      have : 64 * (3 * a * b * c) = 64 * (S ^ 3 - n) := by
        have hS3 : 64 * (S ^ 3 - n) = 192 * d * ((4 * d + 2 * w) ^ 2 - u ^ 2) := by
          dsimp only [n, S]; ring
        have h4dw : 2 * (4 * d + 2 * w) = B0 + C0 := by omega
        have hdiff : 4 * ((4 * d + 2 * w) ^ 2 - u ^ 2) = 4 * (B0 * C0) := by
          linear_combination (2 * (4 * d + 2 * w) + B0 + C0) * h4dw - (2 * u + C0 - B0) * hu2
        have h64n : 64 * (S ^ 3 - n) = 192 * d * (B0 * C0) := by
          linear_combination hS3 + 48 * d * hdiff
        rw [h64n]
        dsimp only [a, b, c, d, B0, C0]
        ring
      omega
    have hcube_id : (S - a) ^ 3 + (S - b) ^ 3 + (S - c) ^ 3 = S ^ 3 - 3 * a * b * c := by
      have hsub : (S - a) + (S - b) + (S - c) = S := by linarith [eq2]
      have hid : ((S - a) + (S - b) + (S - c)) ^ 3 - ((S - a) ^ 3 + (S - b) ^ 3 + (S - c) ^ 3) =
          3 * ((S - a) + (S - b)) * ((S - b) + (S - c)) * ((S - c) + (S - a)) := by ring
      rw [hsub] at hid
      have h1 : (S - a) + (S - b) = c := by linarith [eq2]
      have h2 : (S - b) + (S - c) = a := by linarith [eq2]
      have h3 : (S - c) + (S - a) = b := by linarith [eq2]
      rw [h1, h2, h3] at hid
      linarith
    linarith [hcube_id, eq3]
  · linarith [eq2]
  · dsimp only [b, d]
    linear_combination D * r * s * (r + s + 2 * v) * (-hv)
  · dsimp only [a, b, c]
    linear_combination -r * s * v * hD + D * r * s * hv

/-- Explicit coprime witnesses from the dyadic halving family in all five
reachable residue classes modulo 9: 0, 1, 3, 6, and 8 (including prime -1549
and squarefree 161 and -20339). -/
theorem dyadic_five_mod9_classes :
    (∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = 216 ∧ 216 % 9 = 0) ∧
    (∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = -20339 ∧ (-20339 : ℤ) % 9 = 1) ∧
    (∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = 12261 ∧ 12261 % 9 = 3) ∧
    (∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = -12261 ∧ (-12261 : ℤ) % 9 = 6) ∧
    (∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = -1549 ∧ (-1549 : ℤ) % 9 = 8) := by
  refine ⟨⟨-1, 6, 1, by norm_num⟩, ⟨-26, -19, 16, by norm_num⟩,
    ⟨-29, 31, 19, by norm_num⟩, ⟨29, -31, -19, by norm_num⟩,
    ⟨-11, -7, 5, by norm_num⟩⟩

private theorem mod3_complementary_2_or_7 (x y z : ℤ)
    (h : (x ^ 3 + y ^ 3 + z ^ 3) % 9 = 2 ∨ (x ^ 3 + y ^ 3 + z ^ 3) % 9 = 7) :
    let S := x + y + z
    let a := S - x
    let b := S - y
    let c := S - z
    ¬3 ∣ a ∧ ¬3 ∣ b ∧ ¬3 ∣ c ∧
      ((3 ∣ a - b ∧ ¬3 ∣ b - c) ∨
       (¬3 ∣ a - b ∧ 3 ∣ b - c) ∨
       (¬3 ∣ a - b ∧ ¬3 ∣ b - c ∧ 3 ∣ a - c)) := by
  have tab : ∀ i j k : Fin 9,
      (((i.val : ℤ) ^ 3 + (j.val : ℤ) ^ 3 + (k.val : ℤ) ^ 3) % 9 = 2 ∨
       ((i.val : ℤ) ^ 3 + (j.val : ℤ) ^ 3 + (k.val : ℤ) ^ 3) % 9 = 7) →
      let S : ℤ := i.val + j.val + k.val
      let a := S - i.val
      let b := S - j.val
      let c := S - k.val
      a % 3 ≠ 0 ∧ b % 3 ≠ 0 ∧ c % 3 ≠ 0 ∧
        (((a - b) % 3 = 0 ∧ (b - c) % 3 ≠ 0) ∨
         ((a - b) % 3 ≠ 0 ∧ (b - c) % 3 = 0) ∨
         ((a - b) % 3 ≠ 0 ∧ (b - c) % 3 ≠ 0 ∧ (a - c) % 3 = 0)) := by decide +kernel
  have cube9 (t : ℤ) : t ^ 3 % 9 = (t % 9) ^ 3 % 9 := by
    have : t = t % 9 + 9 * (t / 9) := (Int.emod_add_mul_ediv t 9).symm
    conv_lhs => rw [this]
    have : (t % 9 + 9 * (t / 9)) ^ 3 = (t % 9) ^ 3 + 9 * (3 * (t % 9) ^ 2 * (t / 9) +
      27 * (t % 9) * (t / 9) ^ 2 + 81 * (t / 9) ^ 3) := by ring
    omega
  let ix : Fin 9 := ⟨(x % 9).toNat, by omega⟩
  let iy : Fin 9 := ⟨(y % 9).toNat, by omega⟩
  let iz : Fin 9 := ⟨(z % 9).toNat, by omega⟩
  have hix : (ix.val : ℤ) = x % 9 := by dsimp [ix]; omega
  have hiy : (iy.val : ℤ) = y % 9 := by dsimp [iy]; omega
  have hiz : (iz.val : ℤ) = z % 9 := by dsimp [iz]; omega
  have hmod9 : ((ix.val : ℤ) ^ 3 + (iy.val : ℤ) ^ 3 + (iz.val : ℤ) ^ 3) % 9 =
      (x ^ 3 + y ^ 3 + z ^ 3) % 9 := by
    rw [hix, hiy, hiz]
    have hx := cube9 x
    have hy := cube9 y
    have hz := cube9 z
    omega
  have ht := tab ix iy iz (by omega)
  dsimp only at ht ⊢
  rw [hix, hiy, hiz] at ht
  omega

/-- Sharp 3-adic obstruction for fixed-total elliptic doubling at n ≡ 2 or 7 mod 9:
for every integral representation (x, y, z) of n with pairwise distinct coordinates,
every common clearing denominator D of the elliptic double (A, B, C) on the
fixed-total fiber x + y + z = S must be divisible by 3. In particular, no
denominator-coprime-to-3 point (including every integer point and every dyadic
point on 8n) can ever be the fixed-total elliptic double of an integral point
when n ≡ 2 or 7 mod 9. -/
theorem elliptic_doubling_three_obstruction {n x y z r s D : ℤ}
    (hn : n = x ^ 3 + y ^ 3 + z ^ 3)
    (hmod : n ≡ 2 [ZMOD 9] ∨ n ≡ 7 [ZMOD 9])
    (hcop : IsCoprime r s)
    (hratio : ((x + y + z - x) - (x + y + z - y)) * s =
              ((x + y + z - y) - (x + y + z - z)) * r)
    (hA : r * s ∣ D * (x + y + z - y) * (r + s) ^ 2)
    (hB : r * (r + s) ∣ D * (-(x + y + z - x)) * s ^ 2) :
    3 ∣ D := by
  have hmod' : (x ^ 3 + y ^ 3 + z ^ 3) % 9 = 2 ∨ (x ^ 3 + y ^ 3 + z ^ 3) % 9 = 7 := by
    rw [← hn]
    change n % 9 = 2 % 9 ∨ n % 9 = 7 % 9 at hmod
    omega
  obtain ⟨ha3, hb3, _, hdiff⟩ := mod3_complementary_2_or_7 x y z hmod'
  set S := x + y + z
  set a := S - x
  set b := S - y
  set c := S - z
  have hr_dvd : r ∣ a - b := hcop.dvd_of_dvd_mul_right ⟨b - c, by linear_combination hratio⟩
  have hs_dvd : s ∣ b - c := hcop.symm.dvd_of_dvd_mul_right ⟨a - b, by linear_combination -hratio⟩
  have h3p : Prime (3 : ℤ) := by norm_num
  have h3_factor : 3 ∣ r ∨ 3 ∣ s ∨ 3 ∣ (r + s) := by
    by_cases hgr : 3 ∣ r
    · exact Or.inl hgr
    by_cases hgs : 3 ∣ s
    · exact Or.inr (Or.inl hgs)
    rcases hdiff with ⟨hab, hbc⟩ | ⟨hab, hbc⟩ | ⟨hab, hbc, hac⟩
    · -- 3 ∣ a - b and ¬3 ∣ b - c: from (a - b) * s = (b - c) * r, 3 ∣ (b - c) * r => 3 ∣ r
      have h3m : 3 ∣ (b - c) * r := by
        rw [← hratio]
        exact dvd_mul_of_dvd_left hab s
      exact Or.inl ((h3p.dvd_mul.mp h3m).resolve_left hbc)
    · -- ¬3 ∣ a - b and 3 ∣ b - c: from (a - b) * s = (b - c) * r, 3 ∣ (a - b) * s => 3 ∣ s
      have h3m : 3 ∣ (a - b) * s := by
        rw [hratio]
        exact dvd_mul_of_dvd_left hbc r
      exact Or.inr (Or.inl ((h3p.dvd_mul.mp h3m).resolve_left hab))
    · -- ¬3 ∣ a - b, ¬3 ∣ b - c, 3 ∣ a - c:
      -- (a - c) * s = (a - b) * s + (b - c) * s = (b - c) * (r + s)
      have hrel : (a - c) * s = (b - c) * (r + s) := by linear_combination hratio
      have h3m : 3 ∣ (b - c) * (r + s) := by
        rw [← hrel]
        exact dvd_mul_of_dvd_left hac s
      exact Or.inr (Or.inr ((h3p.dvd_mul.mp h3m).resolve_left hbc))
  have hnot_both : ¬(3 ∣ r ∧ 3 ∣ s) := by
    rintro ⟨h1, h2⟩
    exact h3p.not_isUnit (hcop.isUnit_of_dvd' h1 h2)
  rcases h3_factor with h3r | h3s | h3rs
  · have h3ns : ¬3 ∣ s := fun h => hnot_both ⟨h3r, h⟩
    have h3nrs : ¬3 ∣ r + s := fun h => h3ns (by omega)
    have h3d : 3 ∣ D * b * (r + s) ^ 2 := (dvd_mul_of_dvd_left h3r s).trans hA
    rcases h3p.dvd_mul.mp h3d with hDb | hrs2
    · exact (h3p.dvd_mul.mp hDb).resolve_right hb3
    · exact absurd (h3p.dvd_of_dvd_pow hrs2) h3nrs
  · have h3nr : ¬3 ∣ r := fun h => hnot_both ⟨h, h3s⟩
    have h3nrs : ¬3 ∣ r + s := fun h => h3nr (by omega)
    have h3d : 3 ∣ D * b * (r + s) ^ 2 := (dvd_mul_of_dvd_right h3s r).trans hA
    rcases h3p.dvd_mul.mp h3d with hDb | hrs2
    · exact (h3p.dvd_mul.mp hDb).resolve_right hb3
    · exact absurd (h3p.dvd_of_dvd_pow hrs2) h3nrs
  · have h3ns : ¬3 ∣ s := by
      intro h3s
      have h3r : 3 ∣ r := by omega
      exact hnot_both ⟨h3r, h3s⟩
    have h3d : 3 ∣ D * (-a) * s ^ 2 := (dvd_mul_of_dvd_right h3rs r).trans hB
    rcases h3p.dvd_mul.mp h3d with hDa | hs2
    · exact (h3p.dvd_mul.mp hDa).resolve_right (by rwa [dvd_neg])
    · exact absurd (h3p.dvd_of_dvd_pow hs2) h3ns

/-- The known denominator-2 point P₂ = (55956937, -14232281, -55648340)/2 for 114
has no rational elliptic half on its fixed-total fiber: its halving quartic
(B₀ r² + C₀ s²)(r + s)² + 8 d r² s² = 0 already has no primitive solution mod 7. -/
theorem p2_114_no_rational_half :
    let X : ℤ := 55956937
    let Y : ℤ := -14232281
    let Z : ℤ := -55648340
    let w : ℤ := -27824170
    let d : ℤ := 5215582
    let u : ℤ := 35094609
    let B0 : ℤ := 4 * d + 2 * w - u
    let C0 : ℤ := 4 * d + 2 * w + u
    X ^ 3 + Y ^ 3 + Z ^ 3 = 8 * 114 ∧
    X = 4 * d + u ∧ Y = 4 * d - u ∧ Z = 2 * w ∧
    ∀ r s : ℤ, IsCoprime r s →
      (B0 * r ^ 2 + C0 * s ^ 2) * (r + s) ^ 2 + 8 * d * r ^ 2 * s ^ 2 ≠ 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro r s hcop heq
  have htab : ∀ a b : ZMod 7, (a ≠ 0 ∨ b ≠ 0) →
      ((-69880621 : ZMod 7) * a ^ 2 + (308597 : ZMod 7) * b ^ 2) * (a + b) ^ 2 +
        (41724656 : ZMod 7) * a ^ 2 * b ^ 2 ≠ 0 := by decide
  have hnz : (r : ZMod 7) ≠ 0 ∨ (s : ZMod 7) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨a, b, hab⟩ := hcop
    have hm := congrArg (fun m : ℤ => (m : ZMod 7)) hab
    push_cast at hm
    simp [h1, h2] at hm
    exact (by decide : (0 : ZMod 7) ≠ 1) hm
  have hm := congrArg (fun m : ℤ => (m : ZMod 7)) heq
  push_cast at hm
  exact htab (r : ZMod 7) (s : ZMod 7) hnz (by convert hm using 1)

#print axioms dyadic_identity
#print axioms mul_eight_iff
#print axioms prime_of_dyadic_form
#print axioms dyadic_halving_family
#print axioms dyadic_five_mod9_classes
#print axioms elliptic_doubling_three_obstruction
#print axioms p2_114_no_rational_half
end ThreeCubesResearch.DyadicCancellation
