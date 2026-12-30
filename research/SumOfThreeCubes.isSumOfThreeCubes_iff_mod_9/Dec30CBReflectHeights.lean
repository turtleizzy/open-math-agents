import Dec30CBReflectDescent

/-! A summable uniform majorant across the squarefree coefficients and the slope. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Reflect

open NX.Toric
open scoped Classical

set_option maxHeartbeats 2500000

section Rect

open Finset
variable {r s h x y n N : ℕ}

def bin (P : ℕ→Prop) (N : ℕ) := (Icc 1 N).filter P
def freq (P : ℕ→Prop) (N : ℕ) : ℝ := (bin P N).card / (N:ℝ)

theorem Site.bounds (z : Site (r,s,h) n x y) (d : n≤N) :
    r^5*s^3*h^6*x^4≤(8*N)^2 ∧ s*y^2≤8*N := by
  obtain ⟨-,-,-,-,-,k,a,b,c,j,g,-,e,f,t⟩ := z
  obtain ⟨A,-,C⟩ := g.bounds j
  dsimp only at e f t
  have u : r*x^2≤ s*y^2 := by
    rw [←e,←f]
    exact_mod_cast (show (b.natAbs:ℤ)≤c.natAbs by
      rw [Int.natCast_natAbs,Int.natCast_natAbs];exact g.ordered)
  have v : r^2*s^2*h^3*x*y≤8*N := by
    rw [←t]
    rw [←Int.natCast_natAbs,Int.abs_natCast] at A
    omega
  constructor
  · apply le_trans _ (Nat.pow_le_pow_left v 2)
    calc
      _ = r^4*s^3*h^6*x^2*(r*x^2) := by ring
      _ ≤ r^4*s^3*h^6*x^2*(s*y^2) := Nat.mul_le_mul_left _ u
      _ = _ := by ring
  rw [←f]
  rw [←Int.natCast_natAbs,Int.abs_natCast] at C
  omega

def signed (v : Bool) (n : ℕ) : ℤ := if v then n else -(n:ℤ)

theorem signed_exists (z : ℤ) : ∃ v : Bool, signed v z.natAbs=z := by
  by_cases t : 0≤z
  · exact ⟨true,by unfold signed;simp;omega⟩
  exact ⟨false,by unfold signed;simp [abs_of_neg (lt_of_not_ge t)]⟩

abbrev Pack := ℕ × ℕ × Bool × Bool × Bool
def level (r s h : ℕ) (u : Pack) : ℕ :=
  let x := u.1
  let y := u.2.1
  (signed u.2.2.1 (r^2*s^2*h^3*x*y)+signed u.2.2.2.1 (r*x^2)+
    signed u.2.2.2.2 (s*y^2)).natAbs

theorem Site.image {X Y : ℕ} (v : Site (r,s,h) n x y) (i : x≤X) (j : y≤Y) :
    n ∈ (Icc 1 X ×ˢ Icc 1 Y ×ˢ (univ : Finset (Bool × Bool × Bool))).image (level r s h) := by
  obtain ⟨-,-,-,l,m,k,a,b,c,-,g,-,e,f,t⟩ := v
  obtain ⟨u,q⟩ := signed_exists a
  obtain ⟨v,r⟩ := signed_exists b
  obtain ⟨w,z⟩ := signed_exists c
  refine mem_image.mpr ⟨(x,y,u,v,w),by simp [i,j];exact ⟨l,m⟩,?_⟩
  dsimp only [level]
  rw [←e,←f,←t,q,r,z,g.level,Int.natAbs_natCast]

theorem rectangles (r s h N : ℕ) :
    ∃ X Y : ℕ, (bin (Slice (r,s,h)) N).card ≤ 8*(X*Y) ∧
      r^5*s^5*h^6*(X*Y)^4≤(8*N)^4 := by
  let T := bin (Slice (r,s,h)) N
  by_cases v : T.Nonempty
  · have f (n) (m : n∈T) : ∃ x y, Site (r,s,h) n x y := (mem_filter.mp m).2
    choose! x y f using f
    obtain ⟨i,u,w⟩ := exists_max_image T x v
    obtain ⟨j,q,z⟩ := exists_max_image T y v
    have g : T ⊆ (Icc 1 (x i) ×ˢ Icc 1 (y j) ×ˢ
        (univ : Finset (Bool × Bool × Bool))).image (level r s h) :=
      fun _ m => (f _ m).image (w _ m) (z _ m)
    have b (n) (m : n∈T) : n≤N := (mem_Icc.mp (mem_filter.mp m).1).2
    have a := ((f _ u).bounds (b _ u)).1
    have c := ((f _ q).bounds (b _ q)).2
    refine ⟨x i,y j,((card_le_card g).trans card_image_le).trans ?_,?_⟩
    · simp [Nat.card_Icc]
      ring_nf
      omega
    convert Nat.mul_le_mul a (Nat.pow_le_pow_left c 2) using 1 <;> ring
  rw [not_nonempty_iff_eq_empty] at v
  exact ⟨0,0,by change T.card≤_;rw [v];simp,by simp⟩

#print axioms rectangles

end Rect

section Major

open Filter Topology Finset

def major (I : Key) : ℝ := 64*((I.1:ℝ)^(-(5/4:ℝ)) *
  ((I.2.1:ℝ)^(-(5/4:ℝ))*(I.2.2:ℝ)^(-(6/4:ℝ))))

theorem major_sum : Summable major := by
  have v := Real.summable_nat_rpow.mpr (by norm_num : -(5/4:ℝ)< -1)
  have u := Real.summable_nat_rpow.mpr (by norm_num : -(6/4:ℝ)< -1)
  have V : (0:ℕ→ℝ)≤fun n : ℕ => (n:ℝ)^(-(5/4:ℝ)) := fun _ => Real.rpow_nonneg (by positivity) _
  have U : (0:ℕ→ℝ)≤fun n : ℕ => (n:ℝ)^(-(6/4:ℝ)) := fun _ => Real.rpow_nonneg (by positivity) _
  exact (v.mul_of_nonneg (v.mul_of_nonneg u V U) V
    (fun _ => mul_nonneg (V _) (U _))).mul_left 64

theorem root (z k : ℕ) : ((z:ℝ)^((k:ℝ)/4))^4=(z:ℝ)^k := by
  rw [←Real.rpow_mul_natCast (by positivity),show ((k:ℝ)/4)*((4:ℕ):ℝ)=k by
    push_cast;ring,Real.rpow_natCast]

theorem estimate {r s h N X Y : ℕ} (u : 0<r) (v : 0<s) (w : 0<h)
    (b : r^5*s^5*h^6*(X*Y)^4≤(8*N)^4) :
    (8:ℝ)*((X:ℝ)*Y)≤ major (r,s,h)*N := by
  let M := (r:ℝ)^(5/4:ℝ)*(s:ℝ)^(5/4:ℝ)*(h:ℝ)^(6/4:ℝ)
  have a : major (r,s,h)=(64:ℝ)/M := by
    unfold major M
    dsimp only
    simp only [Real.rpow_neg (Nat.cast_nonneg _)]
    simp [div_eq_mul_inv,mul_assoc,mul_comm]
  have p : 0<M := by unfold M;positivity
  have f : M^4=(r:ℝ)^5*(s:ℝ)^5*(h:ℝ)^6 := by
    unfold M
    rw [mul_pow,mul_pow]
    have R := root r 5
    have S := root s 5
    have H := root h 6
    push_cast at R S H
    rw [R,S,H]
  have q : M*((X:ℝ)*Y)≤(8:ℝ)*N := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (by positivity)
    rw [mul_pow,f]
    exact_mod_cast b
  rw [a,div_mul_eq_mul_div,le_div_iff₀ p]
  linarith only [q]

theorem freq_nonneg (P : ℕ→Prop) (N : ℕ) : 0≤freq P N := by unfold freq;positivity

theorem bounded (I : Key) (N : ℕ) : freq (Slice I) N≤ major I := by
  rcases I with ⟨r,s,h⟩
  have u : 0≤ major (r,s,h) := by unfold major;positivity
  by_cases j : bin (Slice (r,s,h)) N = ∅
  · simpa [freq,j] using u
  obtain ⟨n,k⟩ := nonempty_iff_ne_empty.mpr j
  obtain ⟨i,y⟩ := mem_filter.mp k
  have n0 : 0<N := lt_of_lt_of_le (mem_Icc.mp i).1 (mem_Icc.mp i).2
  obtain ⟨x,y,a,b,c,-⟩ := y
  obtain ⟨X,Y,d,e⟩ := rectangles r s h N
  unfold freq
  rw [div_le_iff₀ (by positivity)]
  exact le_trans (by exact_mod_cast d) (estimate a b c e)

#print axioms major_sum
#print axioms bounded

end Major

end ThreeCubesResearch.Bridge.Reflect
end
