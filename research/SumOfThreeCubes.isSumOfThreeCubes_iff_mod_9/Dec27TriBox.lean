import Dec26GridCubic
import Dec27CubicPellForm
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

/-! A weighted pigeonhole argument in the order ℤ[θ], θ³ = n. -/
namespace ThreeCubesResearch.ThreeFactors
open NormGrid

def side (m : ℕ) := Nat.nthRoot 3 m + 1

theorem volume (m : ℕ) {r : ℕ} (hr : 0 < r) :
    m < side (m*r) * (side m * side (m/r)) := by
  have lim (a : ℕ) : a < side a ^ 3 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have endpt : m < side (m/r)^3*r := (Nat.div_lt_iff_lt_mul hr).mp (lim _)
  apply (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp
  rw [mul_pow,mul_pow]
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le r)
  calc
    m^3*r = m*r * (m*m) := by ring
    _ < side (m*r)^3 * (side m^3 * (side (m/r)^3*r)) :=
      Nat.mul_lt_mul_of_lt_of_lt (lim _) (Nat.mul_lt_mul_of_lt_of_lt (lim _) endpt)
    _ = _ := by ring

theorem delta {m : ℕ} (i j : Fin (side m)) :
    |(i.val:ℤ)-j.val|^3 ≤ (m:ℤ) := by
  have h : |(i.val:ℤ)-j.val| ≤ (Nat.nthRoot 3 m:ℤ) := by
    have hi := i.isLt
    have hj := j.isLt
    unfold side at hi hj
    rw [abs_le]
    omega
  exact (pow_le_pow_left₀ (abs_nonneg _) h 3).trans
    (by exact_mod_cast (Nat.pow_nthRoot_le (n:=3) (a:=m) (.inl (by decide))))

structure Small (n x : ℤ) (A : Vec ℤ) : Prop where
  first : |A.r|^3 ≤ |x| * |n|
  second : |A.s|^3 ≤ |x|
  third : |A.t|^3*|n| ≤ |x|

theorem reduce {x n : ℤ} (hx : x≠0) (hn : n≠0) (w : ℤ) :
    ∃ A : Vec ℤ, Small n x A ∧ x ∣ ev w A ∧ (A.r≠0 ∨ A.s≠0 ∨ A.t≠0) := by
  let m := x.natAbs
  let r := n.natAbs
  have hr : 0<r := Int.natAbs_pos.mpr hn
  let : NeZero m := ⟨(Int.natAbs_pos.mpr hx).ne'⟩
  let D := Fin (side (m*r)) × Fin (side m) × Fin (side (m/r))
  let L : D → ℤ := fun i => i.1.val + (i.2.1.val:ℤ)*w + (i.2.2.val:ℤ)*w^2
  let f : D → ZMod m := fun i => L i
  have h : Fintype.card (ZMod m) < Fintype.card D := by
    simpa only [D,ZMod.card,Fintype.card_prod,Fintype.card_fin] using volume m hr
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f h
  refine ⟨⟨(i.1.val:ℤ)-j.1.val,(i.2.1.val:ℤ)-j.2.1.val,(i.2.2.val:ℤ)-j.2.2.val⟩,⟨?_,?_,?_⟩,?_,?_⟩
  · simpa only [m,r,Nat.cast_mul,Int.natCast_natAbs] using delta i.1 j.1
  · simpa only [m,Int.natCast_natAbs] using delta i.2.1 j.2.1
  · have a := mul_le_mul_of_nonneg_right (delta i.2.2 j.2.2) (Nat.cast_nonneg (α:=ℤ) r)
    have b : ((m/r:ℕ):ℤ)*(r:ℤ) ≤ (m:ℤ) := by exact_mod_cast Nat.div_mul_le_self m r
    simpa only [m,r,Int.natCast_natAbs] using a.trans b
  · have d := ((ZMod.intCast_eq_intCast_iff (L i) (L j) m).mp e).symm.dvd
    rw [show (m:ℤ)=|x| from Int.natCast_natAbs _,abs_dvd] at d
    have eq : ev w ⟨(i.1.val:ℤ)-j.1.val,(i.2.1.val:ℤ)-j.2.1.val,
        (i.2.2.val:ℤ)-j.2.2.val⟩ = L i-L j := by
      simp only [ev,L]
      ring
    rwa [eq]
  · by_contra! z
    apply ne
    dsimp only at z
    exact Prod.ext (Fin.ext (by have := z.1; omega))
      (Prod.ext (Fin.ext (by have := z.2.1; omega)) (Fin.ext (by have := z.2.2; omega)))

#print axioms reduce
end ThreeCubesResearch.ThreeFactors
