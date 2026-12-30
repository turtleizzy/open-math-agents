import Dec30VTMenu

/-! A single divisor menu for all rows at one level, with no upper bound on the entries. -/
namespace ThreeCubesResearch.VT.Menu

open NX.Toric Monitor CubeDetect Finset
open scoped Classical

set_option maxHeartbeats 1900000

variable {n a b c d m w l : ℤ} {G t p : ℕ} {f : ℕ → ℕ}

def Cubes (a b c : ℤ) := ∃ i j k : ℤ, a=i^3 ∧ b=j^3 ∧ c=k^3

def Pass (f : ℕ → ℕ) (t : ℕ) (a b c : ℤ) :=
  ∀ i : ℕ, i<t → ∃ l : ℤ, PellGrid.Cube (f (i+1)) (l*a) ∧
    PellGrid.Cube (f (i+1)) (l*b) ∧ PellGrid.Cube (f (i+1)) (l*c)

def Reject (n : ℤ) (G : ℕ) (f : ℕ → ℕ) (t : ℕ) :=
  ∀ m∈candidates n G, Noncube m → ∃ j : ℕ, j<t ∧ ¬AP.Local (f (j+1)) m

theorem inverse {K : Type} [Field K] {x m w u : K} (z : x≠0) (h : x*m=w^3) (v : u^3=x) :
    (w/u)^3=m := by
  rw [div_pow,v,←h,mul_comm]
  exact mul_div_cancel_right₀ m z

theorem opposite (q : Noncube (a*b^2)) (z : w≠0) (e : a*b^2*m=w^3) : Noncube m := by
  have h := pow_ne_zero 3 z
  rw [←e] at h
  have i : (m:ℚ)≠0 := by exact_mod_cast right_ne_zero_of_mul h
  intro x t
  apply q (w/x)
  exact inverse i (by exact_mod_cast (mul_comm m _).trans e) t

theorem transfer (r : p.Prime) (u : PellGrid.Cube p (l*a)) (v : PellGrid.Cube p (l*b))
    (e : a*b^2*m=w^3) : AP.Local p m := by
  let : Fact p.Prime := ⟨r⟩
  obtain ⟨x,t⟩ := common_cube r u v
  obtain ⟨y,i,h⟩ := u
  obtain ⟨z,j,k⟩ := v
  rw [Int.cast_mul] at h k
  have a0 := right_ne_zero_of_mul (h.trans_ne (pow_ne_zero _ i))
  have b0 := right_ne_zero_of_mul (k.trans_ne (pow_ne_zero _ j))
  refine ⟨w/x,inverse (mul_ne_zero a0 (pow_ne_zero 2 b0)) ?_ t⟩
  have r₀ := congrArg (fun w : ℤ => (w:ZMod p)) e
  push_cast at r₀
  exact r₀

theorem test (n : ℤ) (G B t : ℕ) (h : 2*fee n G+1<3^(t+1)) :
    ∃ f : ℕ → ℕ, f 0=B ∧ Universal f ∧ Reject n G f t := by
  let U := (candidates n G).filter Noncube
  have k : U.card≤fee n G := (card_filter_le ..).trans (price n G)
  have y : ∀ x∈U, Noncube x := fun x r => (mem_filter.mp r).2
  obtain ⟨f,e,r,w⟩ := AP.prefix_test y B t (by omega)
  exact ⟨f,e,r,fun m v a => w m (mem_filter.mpr ⟨v,a⟩)⟩

theorem solve (z : Universal f) (u : Reject n G f t) (q : Row n a b c d)
    (p : Primitive a b c) (dn : d≠0) (l : Int.gcd d c≤G) (h : Pass f t a b c) :
    Cubes a b c := by
  apply q.ratio dn p
  by_contra v
  have i : c≠n := by
    intro k
    have e : a= -b := by linarith only [q.level,k]
    apply v
    exact ⟨-1,by rw [e];push_cast;ring⟩
  obtain ⟨m,y,w,g,e⟩ := record q dn i l
  obtain ⟨j,a₀,v₀⟩ := u m y (opposite (untrivial v (q.nz dn).2.1) g e)
  obtain ⟨_,s,b₀,_⟩ := h j a₀
  exact v₀ (transfer (z.step j).1 s b₀ e)

#print axioms test
#print axioms solve

end ThreeCubesResearch.VT.Menu
