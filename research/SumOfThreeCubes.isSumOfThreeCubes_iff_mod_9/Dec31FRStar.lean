import Dec31FRScale

/-! One central modulus and one larger modulus for each small prime suffice.
For different primes the larger entries need agree only at the central modulus. -/
namespace ThreeCubesResearch.FR

open Stride XS FX.Mesh
set_option maxHeartbeats 900000

def Star (n H : ℤ) (M Q : ℕ) : Prop :=
  ∃ X U V, Patch n H Q X U V ∧
    ∀ p : ℕ, p.Prime → p ≤ M →
      ∃ Y B C, Patch n H (Q*(high M p)^2) Y B C ∧ congr Q Y X

variable {n H : ℤ} {M Q : ℕ}

theorem Star.recover (f : Star n H M Q) (s : Scale n H M Q) : Represented n := by
  by_contra hn
  obtain ⟨X,U,V,x,get⟩ := f
  have nz := MeshSharp.nz_of_absent hn
  have b : (M:ℤ)^2 ≤ cap M :=
    pow_le_pow_right₀ (by have := s.big;omega) (by decide : 2 ≤ (20:ℕ))
  have c : (M:ℤ) ≤ cap M := by
    unfold cap
    exact le_self_pow₀ (by have := s.big;omega) (by decide : 20 ≠ (0:ℕ))
  apply hn
  apply Data.recover (M:=M) (D:=3*dot (cross U V) X) (A:=(3*n) • cross U V)
  refine ⟨s.frame,s.den x nz,single (s.norm x),single (s.nl.trans c),?_,s.alpha x,?_⟩
  · intro i
    apply single
    apply le_trans _ b
    linarith only [s.alpha x i, abs_nonneg (((3*n) • cross U V) i)]
  intro p hp lp
  obtain ⟨Y,B,C,t,e⟩ := get p hp lp
  exact ⟨Y,x.observe t nz hp lp (dvd_mul_right _ _) (dvd_mul_left _ _) e
    (s.room hp lp) s.nn⟩

theorem directions (X : Vec) :
    ∃ U V : Vec, cross U V ≠ 0 ∧ polar U X = 0 ∧ polar V X = 0 := by
  by_cases a : X 0 = 0
  · by_cases b : X 1 = 0
    · exact ⟨![1,0,0],![0,1,0],fun e => by
        have h := congrFun e 2
        change (1:ℤ)*1-0*0=0 at h
        norm_num at h,by simp [polar,a],by simp [polar,b]⟩
    refine ⟨![1,0,0],![0,-(X 2)^2,(X 1)^2],?_,by simp [polar,a],by simp [polar];ring⟩
    intro e
    have h := congrFun e 1
    simp [cross,b] at h
  refine ⟨![-(X 1)^2,(X 0)^2,0],![-(X 2)^2,0,(X 0)^2],?_,
    by simp [polar];ring,by simp [polar];ring⟩
  intro e
  have h := congrFun e 0
  simp [cross,a] at h

theorem constant (x : Represented n) :
    ∃ H : ℤ, 0 ≤ H ∧ ∀ M Q : ℕ, 0 < Q → Star n H M Q := by
  obtain ⟨a,b,c,f⟩ := x
  let X : Vec := ![a,b,c]
  obtain ⟨U,V,t,u,v⟩ := directions X
  let H := max (sz X) (max (sz U) (sz V))
  have p : sz X ≤ H := le_max_left _ _
  have k : 0 ≤ H := (sz_nonneg _).trans p
  have patch (q : ℕ) (g : 0 < q) : Patch n H q X U V := by
    have m : (q:ℤ)^2 ∣ cube X - n := by rw [show cube X = n from f,sub_self];simp
    refine ⟨g,?_,le_max_of_le_right (le_max_left _ _),le_max_of_le_right (le_max_right _ _),
      t,m,(hit_move g m _).mpr (by simp [u]),(hit_move g m _).mpr (by simp [v])⟩
    exact p.trans (le_mul_of_one_le_left k (by omega))
  refine ⟨H,k,fun M Q g => ⟨X,U,V,patch Q g,?_⟩⟩
  intro p hp lp
  have w : 0 < high M p := pow_pos hp.pos _
  exact ⟨X,U,V,patch _ (by positivity),fun i => by simp⟩

#print axioms Star.recover
#print axioms constant

end ThreeCubesResearch.FR
