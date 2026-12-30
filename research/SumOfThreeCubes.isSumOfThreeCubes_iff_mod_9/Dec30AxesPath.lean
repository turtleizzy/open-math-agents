import Dec30AxesEscape

/-! One unbounded component suffices for a fixed rational function. -/
namespace ThreeCubesResearch.Axes

open Finset

def Unbounded (G : Site → Prop) :=
  ∃ x, G x ∧ ∀ m : ℕ, ∃ y, G y ∧ Linked G x y ∧ m≤ rad y

theorem component {G S : Site → Prop} {N : ℕ} (p : 0< N)
    (north_edge : ∀ x, N≤ rad x → ¬G x → x.1=0 → S x)
    (east_edge : ∀ x, N≤ rad x → ¬G x → x.2=0 → ¬S x)
    (step : ∀ x y, N≤ rad x → N≤ rad y → ¬G x → ¬G y → Near x y → S x → S y) :
    Unbounded G := by
  by_contra bad
  have k (x : Site) : ∃ r : ℕ, G x → ∀ y, G y → Linked G x y → rad y< r := by
    by_cases v : G x
    · have z : ¬∀ m : ℕ, ∃ y, G y ∧ Linked G x y ∧ m≤ rad y := fun q => bad ⟨x,v,q⟩
      push Not at z
      obtain ⟨r,f⟩ := z
      exact ⟨r,fun _ => f⟩
    · exact ⟨0,fun h => (v h).elim⟩
  choose r f using k
  let D := range (N+2) ×ˢ range (N+2)
  obtain ⟨y,h,l⟩ := escape p north_edge east_edge step (N+∑ x ∈ D,r x)
  rcases l with e|⟨g,x,w,t,u⟩
  · omega
  · have v := f x t y g u
    have a : x ∈ D := by simp [D];unfold rad at w;omega
    have s := single_le_sum (f:=r) (fun _ _ => Nat.zero_le _) a
    exact v.not_ge (s.trans ((Nat.le_add_left _ _).trans h))

/-- It suffices to label the excluded sites by directions which are
constant on neighboring excluded sites and do not meet both axes. -/
theorem path {G : Site → Prop} {N : ℕ} (p : 0< N) {ι : Type} (F : Site → ι)
    (step : ∀ x y, N≤ rad x → N≤ rad y → ¬G x → ¬G y → Near x y → F x=F y)
    (axes : ∀ x y, N≤ rad x → N≤ rad y → ¬G x → ¬G y → x.1=0 → y.2=0 → F x≠F y) :
    Unbounded G := by
  let S (x : Site) := ∃ z : Site, N≤ rad z ∧ ¬G z ∧ z.1=0 ∧ F z=F x
  apply component (G:=G) (S:=S) p
  · exact fun x a b c => ⟨x,a,b,c,rfl⟩
  · rintro y a b c ⟨x,u,v,w,k⟩
    exact axes x y u a v b w c k
  · rintro x y a b u v n ⟨z,s,h,j,k⟩
    exact ⟨z,s,h,j,k.trans (step x y a b u v n)⟩

#print axioms path

end ThreeCubesResearch.Axes
