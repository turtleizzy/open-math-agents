import Dec29ICNFrame

/-! Every residue degree and every leading power occurs below
the weight of the local parameter. -/
namespace ThreeCubesResearch.ICN.Part
open Polynomial Filter
variable {R K : Type*} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
  {θ : K} {a b u : R} {h d n : ℚ} {E : ℕ → R →+* ℝ} {G : R →+* K[X]}
  {L : ℕ → ℝ}

def Items (E : ℕ → R →+* ℝ) (L : ℕ → ℝ) (G : R →+* K[X]) (θ : K)
    (d e : ℤ) (w : ℝ) : Prop :=
  ∃ p : R, Head θ (G p) d e ∧ Track L (fun i => E i p) w

theorem Frame.catalog (f : Frame E L G θ 0 a b u h d) (t : θ ≠ 0)
    (ht : θ^3=(n:K)) (e : Tendsto L atTop atTop) : Catalog (Items E L G θ) := by
  have all : ∀ j, ∃ a b u h d, Frame E L G θ j a b u h d := by
    intro j
    induction j with
    | zero => exact ⟨_,_,_,_,_,f⟩
    | succ j ih =>
      obtain ⟨_,_,_,_,_,v⟩ := ih
      exact v.move t e
  constructor
  · exact ⟨1,by rw [map_one];exact Head.one _,by simpa using Track.const one_ne_zero L⟩
  · rintro _ _ _ _ _ _ ⟨x,p,hx⟩ ⟨y,q,hy⟩
    exact ⟨x*y,by rw [map_mul];exact p.mul q t,by simpa using hx.mul hy⟩
  · intro j
    obtain ⟨_,_,_,_,_,v⟩ := all j
    exact ⟨_,v.db,v.wb⟩
  intro j
  obtain ⟨_,_,u,_,_,v⟩ := all j
  refine ⟨u,?_,?_⟩
  · simp only [right]
    exact v.du.shift t ht (by omega)
  rw [←value_right]
  exact v.rel.trace e (value_pos j) v.wa v.wb v.hn

theorem start_frame (p : Relation a b u h d) (t : θ ≠ 0)
    (hh : h≠0) (hd : d≠0) (ht : θ^3=(n:K))
    (e : Tendsto L atTop atTop)
    (ha : Track L (fun i => E i a) rho) (hb : Track L (fun i => E i b) 1)
    (ga : G a=C θ) (gb : G b=0) (gu : G u=X) :
    ∃ a' b' u' h' d', Frame E L G θ 0 a' b' u' h' d' := by
  have hp := p.smaller e one_pos (by simpa using ha) hb
  have e₀ : value 0 = 3-rho := by simp [value,left]
  have e₁ : rho*value 0=1 := by rw [e₀];linear_combination -rho_eq
  have hx : Head θ (-(C (h:K) * C θ ^ 2)) 0 (-1) := by
    have hs : Head θ (-(C (h:K) * C θ ^ 2)) 0 2 := by
      rw [←map_pow,←map_mul,←map_neg]
      refine ⟨by simp [t,hh],by simp only [natDegree_C,Nat.cast_zero],-h,?_⟩
      simp
    exact hs.shift t ht (by decide)
  refine ⟨_,_,_,_,_,p.next.2,mul_ne_zero hh hd,mul_ne_zero hh (pow_ne_zero _ hd),
    by rw [e₁];exact hb,by simpa [e₀] using hp,by simp [gb,left],?_,?_⟩
  · simpa [ga,gb,gu,left] using hx
  · simpa [ga,gb,gu,left] using hx.mul (Head.X θ) t

theorem residue_top (p : Relation a b u h d) (t : θ ≠ 0)
    (hh : h≠0) (hd : d≠0) (ht : θ^3=(n:K))
    (e : Tendsto L atTop atTop)
    (ha : Track L (fun i => E i a) rho) (hb : Track L (fun i => E i b) 1)
    (ga : G a=C θ) (gb : G b=0) (gu : G u=X)
    (D Y : ℤ) (hD : 0 ≤ D) :
    ∃ (P : R) (w : ℝ), w < 1 ∧ Head θ (G P) D Y ∧ Track L (fun i => E i P) w := by
  obtain ⟨_,_,_,_,_,f⟩ := start_frame p t hh hd ht e ha hb ga gb gu
  obtain ⟨_,w,hw,hl,P,P₁,P₂⟩ := (f.catalog t ht e).every D Y hD
  exact ⟨P,w,hl,P₁.shift t ht hw,P₂⟩

#print axioms Frame.catalog
#print axioms start_frame
#print axioms residue_top
end ThreeCubesResearch.ICN.Part
