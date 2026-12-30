import Dec30AxesSquare

/-! Monochromatic neighboring obstructions cannot surround the origin while staying separated on the axes. -/
namespace ThreeCubesResearch.Axes

open Color Finset

def rad (v : Site) := v.1+v.2

theorem rad_limit {x y : Site} (h : Near x y) : rad y≤ rad x+2 := by
  unfold rad
  unfold Near at h
  omega

/-- Connectivity expressed by transport of arbitrary predicates along edges. -/
def Linked (G : Site → Prop) (x y : Site) :=
  ∀ P : Site → Prop, P x → (∀ u v, G u → G v → Near u v → P u → P v) → P y

def Reach (G : Site → Prop) (N : ℕ) (y : Site) :=
  rad y< N ∨ (G y ∧ ∃ x, rad x≤ N+1 ∧ G x ∧ Linked G x y)

variable {G : Site → Prop} {N : ℕ} {S : Site → Prop}

theorem front {x y : Site} (a : Reach G N x) (b : ¬Reach G N y) (n : Near x y) :
    N≤ rad y ∧ ¬G y := by
  have hy : N≤ rad y := le_of_not_gt (fun h => b (Or.inl h))
  refine ⟨hy,fun g => b (Or.inr ⟨g,?_⟩)⟩
  rcases a with u|⟨k,w,v,f,p⟩
  · exact ⟨y,by have := rad_limit n;omega,g,fun _ h _ => h⟩
  · exact ⟨w,v,f,fun P h e => e x y k g n (p P h e)⟩

theorem escape (p : 0< N)
    (north_edge : ∀ x, N≤ rad x → ¬G x → x.1=0 → S x)
    (east_edge : ∀ x, N≤ rad x → ¬G x → x.2=0 → ¬S x)
    (step : ∀ x y, N≤ rad x → N≤ rad y → ¬G x → ¬G y → Near x y → S x → S y)
    (m : ℕ) : ∃ x, m≤ rad x ∧ Reach G N x := by
  classical
  let red (x : Site) := x.1=0 ∨ (x.2≠0 ∧ S x)
  let f (x : Site) : Color := if Reach G N x then start else if red x then north else east
  have origin : Reach G N (0,0) := Or.inl p
  have base : f (0,0)=start := if_pos origin
  have x (i : ℕ) : f (i,0)≠north := by
    by_cases e : i=0
    · subst i;rw [base];decide
    · by_cases u : Reach G N (i,0) <;> simp [f,red,e,u]
  have y (j : ℕ) : f (0,j)≠east := by
    by_cases u : Reach G N (0,j) <;> simp [f,red,u]
  have first (a : Site) : f a=start ↔ Reach G N a := by
    by_cases u : red a <;> by_cases h : Reach G N a <;> simp [f,u,h]
  have only (a : Site) (h : N≤ rad a) (k : ¬G a) : red a ↔ S a := by
    constructor
    · rintro (v|v)
      · exact north_edge _ h k v
      · exact v.2
    · intro v
      exact Or.inr ⟨fun e => east_edge _ h k e v,v⟩
  by_contra bad
  push Not at bad
  apply square f m base x y _ (fun a k e => bad a k ((first a).mp e))
  intro a b c ab ac bc u v w
  have r := (first a).mp u
  have nb : ¬Reach G N b := fun i => by have := (first b).mpr i;rw [v] at this;contradiction
  have nc : ¬Reach G N c := fun i => by have := (first c).mpr i;rw [w] at this;contradiction
  obtain ⟨hb,kb⟩ := front r nb ab
  obtain ⟨hc,kc⟩ := front r nc ac
  have rb : red b := by by_contra l;simp [f,nb,l] at v
  have rc := (only c hc kc).mpr (step b c hb hc kb kc bc ((only b hb kb).mp rb))
  simp [f,nc,rc] at w

#print axioms escape

end ThreeCubesResearch.Axes
