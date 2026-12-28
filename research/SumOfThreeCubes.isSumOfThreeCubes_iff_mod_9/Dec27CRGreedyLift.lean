import Dec27CRLift
import InertPrimeCancellation

/-! A unit target can be hit by a short cube with an exactly prescribed
order of the remaining error. Keep either of two consecutive representatives
of the root class, chosen on opposite sides of an arbitrary real-scale
integer center. -/

namespace ThreeCubesResearch.CubicReturn.Greedy
open InertPrimeCancellation Line

variable {p k : ℕ} [Fact p.Prime] {a n q x : ℤ}

private theorem three_ne (hi : p%3=2) : (3:ZMod p) ≠ 0 := by
  intro h
  have h' : p∣3 := (CharP.cast_eq_zero_iff (ZMod p) p 3).mp (by simpa using h)
  have : p=3 := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp h'
  omega

private theorem unit_root (hi : p%3=2) (ha : (a:ZMod p)≠0) (hn : (n:ZMod p)≠0)
    (k : ℕ) : ∃ s : ℤ, (p:ℤ)^k ∣ a*s^3-n := by
  obtain ⟨u,hu⟩ := (cube_bijective hi).2 ((n:ZMod p)/a)
  change u^3=(n:ZMod p)/a at hu
  have nz : u≠0 := fun h => (div_ne_zero hn ha) (by rw [←hu,h];simp)
  have he : (p:ℤ)∣a*(u.val:ℤ)^3-n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simp [hu,mul_div_cancel₀ _ ha]
  refine cube_regular p _ _ _ ?_ he k
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact mul_ne_zero (mul_ne_zero (three_ne hi) ha) (pow_ne_zero 2 nz)

private theorem centered {M : ℤ} (hM : 0<M) (hq : 0<q) (H : ℤ) (s : ℤ)
    (hs : q∣a*s^3-n) :
    ∃ x v : ℤ, n=a*x^3+q*v ∧ 0≤M*x-H ∧ M*x-H<M*q := by
  let t := (M*s-H)/(M*q)
  let x := s-q*t
  have e : M*x-H=(M*s-H)%(M*q) := by
    rw [Int.emod_def]
    unfold x t
    ring
  have he : x ≡ s [ZMOD q] := Int.modEq_iff_dvd.mpr ⟨t,by unfold x;ring⟩
  obtain ⟨v,hv⟩ := ((he.pow 3).mul_left a |>.trans (Int.modEq_iff_dvd.mpr hs).symm).dvd
  refine ⟨x,v,by omega,?_⟩
  rw [e]
  exact ⟨Int.emod_nonneg _ (mul_pos hM hq).ne',Int.emod_lt_of_pos _ (mul_pos hM hq)⟩

theorem lift (hi : p%3=2) (ha : (a:ZMod p)≠0) (hn : (n:ZMod p)≠0)
    (hk : 0<k) {M : ℤ} (hM : 0<M) (H : ℤ) :
    ∃ x v : ℤ, n=a*x^3+(p:ℤ)^k*v ∧ (v:ZMod p)≠0 ∧ |M*x-H|≤M*(p:ℤ)^k := by
  let q := (p:ℤ)^k
  have hp : p.Prime := Fact.out
  have hq : 0<q := pow_pos (by exact_mod_cast hp.pos) _
  have q0 : (q:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    (dvd_pow_self _ hk.ne')
  obtain ⟨s,hs⟩ := unit_root hi ha hn k
  obtain ⟨x,v,he,hl,hr⟩ := centered hM hq H s hs
  have xu : (x:ZMod p) ≠ 0 := by
    intro h
    apply hn
    rw [he]
    simp [q0,h]
  by_cases hv : (v:ZMod p)=0
  · let w := v+a*(3*x^2-3*x*q+q^2)
    refine ⟨x-q,w,?_,?_,?_⟩
    · change n = a*(x-q)^3+q*w
      unfold w
      linear_combination he
    · have hh := three_ne hi
      simp [w,q0,hv,hh,ha,xu]
    · change |M*(x-q)-H|≤M*q
      rw [abs_le,mul_sub]
      omega
  refine ⟨x,v,he,hv,?_⟩
  rw [abs_of_nonneg hl]
  exact hr.le

#print axioms lift
end ThreeCubesResearch.CubicReturn.Greedy
