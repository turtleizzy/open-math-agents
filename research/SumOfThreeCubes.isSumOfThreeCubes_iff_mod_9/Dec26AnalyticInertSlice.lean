import Dec26AnalyticEisensteinObstruction
import InertResidualFactors
import Mathlib.RingTheory.Int.Basic

/-! Ordinary integer impossibility for the entire inert-prime family. -/
namespace ThreeCubesResearch.Dec26AnalyticInertSlice
open Dec26AnalyticEisensteinObstruction EisensteinResidual QuadraticAlgebra
open InertResidualFactors

private theorem primitive {D a b w : ℤ}
    (support : ∀ p : ℕ, p.Prime → (p:ℤ)∣D → p%3=2 ∧ ¬(p:ℤ)^2∣D)
    (tr : 2*a-b=D) (norm : Q a b=w^3) : IsCoprime a b := by
  rw [Int.isCoprime_iff_nat_coprime]
  by_contra hn
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have aa : (p:ℤ)∣a := Int.natAbs_dvd_natAbs.mp (by simpa using ha)
  have bb : (p:ℤ)∣b := Int.natAbs_dvd_natAbs.mp (by simpa using hb)
  have pp := Nat.prime_iff_prime_int.mp hp
  obtain ⟨u,rfl⟩ := aa
  obtain ⟨v,rfl⟩ := bb
  obtain ⟨hin,hfree⟩ := support p hp ⟨2*u-v,by rw [←tr]; ring⟩
  have pn : (p:ℤ)∣w^3 := ⟨p*(Q u v),by rw [←norm]; unfold Q; ring⟩
  obtain ⟨t,rfl⟩ := pp.dvd_of_dvd_pow pn
  have uv : Q u v=p*t^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 pp.ne_zero)
    unfold Q at *
    linear_combination norm
  have pu (i j : ℤ) (hj : (p:ℤ)∣Q i j) : (p:ℤ)∣j := by
    by_cases nj : j=0
    · simp [nj]
    let g : ℤ := j.gcd i
    let m := j/g
    let l := i/g
    have mj : m*g=j := Int.ediv_mul_cancel (Int.gcd_dvd_left j i)
    have li : l*g=i := Int.ediv_mul_cancel (Int.gcd_dvd_right j i)
    have co : IsCoprime m l := Int.isCoprime_iff_gcd_eq_one.mpr
      (Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left nj)
    have hm : (p:ℤ)∣g^2*Q l m := by
      rw [←mj,←li] at hj
      convert hj using 1
      unfold Q
      ring
    have pg := pp.dvd_of_dvd_pow ((inert_coprime hp hin co.symm).dvd_of_dvd_mul_right hm)
    rw [←mj]; exact dvd_mul_of_dvd_right pg _
  have dv : (p:ℤ)∣Q u v := ⟨t^3,uv⟩
  have eq : Q v u=Q u v := by unfold Q; ring
  obtain ⟨r,rfl⟩ := pu v u (eq ▸ dv)
  obtain ⟨s,rfl⟩ := pu (p*r) v dv
  exact hfree ⟨2*r-s,by rw [←tr]; ring⟩

private theorem trace_impossible {a b D w : ℤ}
    (hd : (D:ZMod 9)=7) (odd : D%2=1)
    (support : ∀ p : ℕ, p.Prime → (p:ℤ)∣D → p%3=2 ∧ ¬(p:ℤ)^2∣D)
    (tr : 2*a-b=D) (norm : Q a b=w^3) : False := by
  let z : Eis := ⟨a,b⟩
  have ab := primitive support tr norm
  have cop3 : IsCoprime 3 (a^2-a*b+b^2) := by
    apply Int.prime_three.coprime_iff_not_dvd.mpr
    intro h
    have modD : (9:ℤ)∣D-7 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
      (by push_cast; rw [hd]; decide)
    have hn : (3:ℤ)∣D^2 := by
      obtain ⟨s,hs⟩ := h
      refine ⟨4*s-b^2,?_⟩
      rw [←tr]
      linear_combination 4*hs
    have dd := Int.prime_three.dvd_of_dvd_pow hn
    omega
  have prod : z*star z=(w:Eis)^3 := by
    rw [←algebraMap_norm_eq_mul_star]
    have he : z.norm=w^3 := by simpa [norm_formula,z,Q] using norm
    rw [he]; simp
  obtain ⟨t,v,e⟩ := exists_associated_pow_of_mul_eq_pow'
    (EisensteinCube.conjugates_coprime ab cop3) prod
  let R := realCube t.re t.im
  let S := imagCube t.re t.im
  have hr : (t^3).re=R := by simp [R,realCube,pow_succ,re_mul,im_mul]; ring
  have hi : (t^3).im=S := by simp [S,imagCube,pow_succ,re_mul,im_mul]; ring
  have er : a= R*(v:Eis).re-S*(v:Eis).im := by
    simpa [z,re_mul,hr,hi,sub_eq_add_neg,mul_assoc] using (congrArg QuadraticAlgebra.re e).symm
  have ei : b= R*(v:Eis).im+S*(v:Eis).re-S*(v:Eis).im := by
    simpa [z,im_mul,hr,hi,sub_eq_add_neg,mul_assoc,add_comm,add_left_comm,add_assoc] using
      (congrArg QuadraticAlgebra.im e).symm
  have ob : 2∣(2*R-S) := ordinary_even _ _
  have negD : ((-D:ℤ):ZMod 9)=2 := by push_cast; rw [hd]; decide
  have exclude (x y : ℤ) : rotated x y≠D ∧ rotated x y≠ -D :=
    ⟨by simpa using rotated_denominators (e:=1) (a:=x) (b:=y) (by decide) (Or.inr hd),
     by simpa using rotated_denominators (e:=1) (a:=x) (b:=y) (by decide) (Or.inl negD)⟩
  have e1 : -R-S≠D ∧ -R-S≠ -D := exclude _ _
  have e2 : -R+2*S≠D ∧ -R+2*S≠ -D := by
    change -realCube _ _+2*imagCube _ _≠D ∧ -realCube _ _+2*imagCube _ _≠ -D
    rw [other_rotation]
    exact exclude _ _
  have uv := EisensteinCube.unit_cases v
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at uv
  rcases uv with ⟨u₁,u₂⟩|⟨u₁,u₂⟩|⟨u₁,u₂⟩|⟨u₁,u₂⟩|⟨u₁,u₂⟩|⟨u₁,u₂⟩ <;>
    simp [u₁,u₂] at er ei <;> omega

theorem no_integer_pair_sum_one {D n x y z : ℤ} (hn : 4*n=1-D^2)
    (hd : (D:ZMod 9)=7) (odd : D%2=1)
    (support : ∀ p : ℕ, p.Prime → (p:ℤ)∣D → p%3=2 ∧ ¬(p:ℤ)^2∣D)
    (sum : x+y=1) : x^3+y^3+z^3≠n := by
  intro h
  let u := x-y
  let a := (D+u)/2
  have tr : 2*a-u=D := by dsimp [a,u]; omega
  apply trace_impossible hd odd support tr (w:= -z)
  have rel := slice_identity sum hn h
  change D^2+3*u^2=4*(-z)^3 at rel
  apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
  rw [←tr] at rel
  unfold Q
  linear_combination rel

theorem represented_but_plane_empty :
    ((-46:ℤ)^3+(-19)^3+29^3= -79806) ∧
    ∀ x y z : ℤ, x+y=1 → x^3+y^3+z^3≠ -79806 := by
  refine ⟨by decide,fun x y z sum => no_integer_pair_sum_one (D:=565)
    (by decide) (by decide) (by decide) (fun p hp div => ?_) sum⟩
  have fact : (565:ℤ)=5*113 := by decide
  rw [fact] at div
  have pp := Nat.prime_iff_prime_int.mp hp
  rcases pp.dvd_mul.mp div with h|h
  · have eq : p=5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast h)
    subst p; decide
  · have eq : p=113 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast h)
    subst p; decide

#print axioms represented_but_plane_empty
#print axioms no_integer_pair_sum_one
end ThreeCubesResearch.Dec26AnalyticInertSlice
