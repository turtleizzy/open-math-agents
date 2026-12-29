import Dec29SevenLattices

/-! Counting points via the first minimum of each lattice in an explicit pair. -/
namespace ThreeCubesResearch.Seven

open Stride FX.Mesh Finset

def lower (f : Vec → Vec) (L : ℤ) := ∀ x, f x≠0 → L≤ sz (f x)
def inside (f : Vec → Vec) (R : ℤ) (S : Finset Vec) :=
  ∀ x∈S, (∃ y, x=f y) ∧ sz x≤ R

variable {f l : Vec → Vec} {L M D K R N G t g d : ℤ} {S : Finset Vec}

theorem volume (closed : ∀ x y, f x-f y=f (x-y))
    (prod : ∀ x y, cross (f x) (f y)=K • l (cross x y))
    (vol : ∀ x y z, det (f x) (f y) (f z)=D*det x y z)
    (hK : 0< K) (hD : 0< D) (a : lower f L) (b : lower l M)
    (h : inside f R S) :
    S.card≤1 ∨ (S.card:ℤ)*L≤4*R ∨ (S.card:ℤ)*(K*M)≤32*R^2 ∨
      (S.card:ℤ)*D≤384*R^3 := by
  apply rank_bound (P:=fun u => ∃ x, u=f x) (fun x hx => (h x hx).2) _ _ _ hD
  · rintro _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ ⟨z,rfl⟩ e
    rw [vol] at e ⊢
    exact Int.le_of_dvd (abs_pos.mpr e) ((dvd_abs _ _).mpr (dvd_mul_right _ _))
  · intro x hx y hy
    obtain ⟨v,rfl⟩ := (h x hx).1
    obtain ⟨w,rfl⟩ := (h y hy).1
    exact ⟨v-w,closed _ _⟩
  · rintro _ ⟨x,rfl⟩
    exact a x
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ e
    rw [prod] at e ⊢
    rw [sc_sz,abs_of_pos hK]
    exact mul_le_mul_of_nonneg_left (b _ (fun q => e (by rw [q,smul_zero]))) hK.le

theorem primal_bound (p : 0< N) (q : 0< G) (a : lower (primal N G t g d) L)
    (b : lower (dual N G t g d) M) (h : inside (primal N G t g d) R S) :
    S.card≤1 ∨ (S.card:ℤ)*L≤4*R ∨ (S.card:ℤ)*(N*G*M)≤32*R^2 ∨
      (S.card:ℤ)*(G^2*N^3)≤384*R^3 :=
  volume (primal_sub _ _ _ _ _) (primal_cross _ _ _ _ _) (primal_det _ _ _ _ _)
    (by positivity) (by positivity) a b h

theorem dual_bound (p : 0< N) (q : 0< G) (a : lower (primal N G t g d) L)
    (b : lower (dual N G t g d) M) (h : inside (dual N G t g d) R S) :
    S.card≤1 ∨ (S.card:ℤ)*M≤4*R ∨ (S.card:ℤ)*(N*L)≤32*R^2 ∨
      (S.card:ℤ)*(G*N^3)≤384*R^3 :=
  volume (dual_sub _ _ _ _ _) (dual_cross _ _ _ _ _) (dual_det _ _ _ _ _)
    p (by positivity) b a h

#print axioms primal_bound
#print axioms dual_bound

end ThreeCubesResearch.Seven
