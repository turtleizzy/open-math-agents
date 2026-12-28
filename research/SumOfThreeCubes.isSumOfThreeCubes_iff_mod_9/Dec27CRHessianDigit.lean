import Dec27CRHessianChart
import Dec27CRLift

/-! Three-adic normalization of the integer Hessian chart. -/
namespace ThreeCubesResearch.CRHessian.Chart

def Seed (f : ℤ) : Prop :=
  f ≡ 1 [ZMOD 2187] ∨ f ≡ 7 [ZMOD 2187] ∨ f ≡ 13 [ZMOD 2187] ∨
    f%9=0 ∨ f%9=6

def Good (f r : ℤ) : Prop :=
  3 ∣ p f r ∧ 3 ∣ q f r ∧
   ((¬3∣w f r) ∧ 9∣g f r ∧ ¬27∣g f r ∨
    3∣w f r ∧ (¬9∣w f r) ∧ 81∣g f r ∧ ¬243∣g f r ∨
    9∣w f r ∧ (¬27∣w f r) ∧ 729∣g f r ∧ ¬2187∣g f r)

variable {f r y z d : ℤ}

theorem residue (h : f ≡ y [ZMOD d]) (i : r ≡ z [ZMOD d]) :
    p f r ≡ p y z [ZMOD d] ∧ q f r ≡ q y z [ZMOD d] ∧
    w f r ≡ w y z [ZMOD d] ∧ g f r ≡ g y z [ZMOD d] := by
  have a := (h.pow 2).add_right 3
  have b : c f r ≡ c y z [ZMOD d] :=
    ((((h.sub_right 2).mul_left 3).mul i).add_left 1).add
      ((a.mul_left 3).mul (i.pow 2))
  have e : k f r ≡ k y z [ZMOD d] :=
    (h.add (a.mul i)).mul (((((h.mul_left 2).sub_right 3).mul i).add_left 1).add
      (a.mul (i.pow 2)))
  have l := (i.mul_left 3).sub_left 1
  have hp : p f r ≡ p y z [ZMOD d] := (b.add (l.mul_left 2)).add e
  have hq : q f r ≡ q y z [ZMOD d] := (((b.mul_left 2).add_right 3).sub e).add l
  exact ⟨hp,hq,((((h.sub_right 1).mul_left 3).mul i).add_left 1).add
      ((a.mul_left 2).mul (i.pow 2)), (b.mul hq).add ((e.add_left 1).mul hp)⟩

theorem good_of (h : f ≡ y [ZMOD 2187]) (i : r ≡ z [ZMOD 2187])
    (e : Good y z) : Good f r := by
  obtain ⟨a,b,c,d⟩ := residue h i
  unfold Int.ModEq at a b c d
  unfold Good at *
  omega

theorem good_zero (u : f%9=0 ∨ f%9=6) (i : r ≡ 0 [ZMOD 2187]) :
    Good f r := by
  apply good_of (Int.ModEq.refl f) i
  have d : 9∣f^2+3*f+9 ∧ ¬27∣f^2+3*f+9 := by
    have e : f^2+3*f+9 ≡ (f%9)^2+3*(f%9)+9 [ZMOD 27] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-((f%9+f+3)/3)*(f/9),?_⟩
      have e1 : 3*((f%9+f+3)/3)=f%9+f+3 := by omega
      have e2 : 9*(f/9)=f-f%9 := by omega
      linear_combination (9*(f/9))*e1+(f%9+f+3)*e2
    unfold Int.ModEq at e
    rcases u with u|u <;> rw [u] at e <;> norm_num at e <;> omega
  have eq : g f 0=f^2+3*f+9 := by unfold g p q c k;ring
  unfold Good
  rw [eq]
  have eq₁ : p f 0=3+f := by unfold p c k;ring
  have eq₂ : q f 0=6-f := by unfold q c k;ring
  have eq₃ : w f 0=1 := by unfold w;ring
  rw [eq₁,eq₂,eq₃]
  omega

theorem choose_r (h : Seed f) :
    ∃ z : ℤ, ∀ i : ℤ, i ≡ z [ZMOD 2187] → Good f (base f*i) := by
  have step (h : f%3=1) (t : ℤ) (e : Good f t) :
      ∃ z : ℤ, ∀ i : ℤ, i ≡ z [ZMOD 2187] → Good f (base f*i) := by
    obtain ⟨b,hb⟩ : 3∣f-1 := by omega
    have cp : IsCoprime (base f) 3 := by
      refine ⟨1,-(b*(f+1)+3*f+4),?_⟩
      unfold base
      linear_combination (f+1)*hb
    obtain ⟨a,b,eq⟩ : IsCoprime (base f) 2187 := cp.pow_right (n:=7)
    refine ⟨a*t,fun i hi => good_of (Int.ModEq.refl f)
      ((hi.mul_left (base f)).trans ?_) e⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨b*t,by linear_combination -t*eq⟩
  rcases h with h|h|h|h
  · exact step (by unfold Int.ModEq at h;omega) 5
      (good_of h (Int.ModEq.refl _) (by unfold Good; decide +kernel))
  · exact step (by unfold Int.ModEq at h;omega) (-1)
      (good_of h (Int.ModEq.refl _) (by unfold Good; decide +kernel))
  · exact step (by unfold Int.ModEq at h;omega) 11
      (good_of h (Int.ModEq.refl _) (by unfold Good; decide +kernel))
  exact ⟨0,fun _ hi => good_zero h (by simpa using hi.mul_left (base f))⟩

#print axioms residue
#print axioms good_of
#print axioms good_zero
#print axioms choose_r
end ThreeCubesResearch.CRHessian.Chart
