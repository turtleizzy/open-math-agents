import Dec29RegDegreeTangent
import Mathlib.Tactic.Ring

/-! Images of single basis vectors and pairs modulo nine. -/
namespace ThreeCubesResearch.RegDegree

private theorem representative (x : ℤ) :
    ∃ a : ℤ, -1≤a ∧ a≤1 ∧ 3 ∣ x-a ∧ 9 ∣ x^3-a := by
  rcases show 3 ∣ x ∨ 3 ∣ x-1 ∨ 3 ∣ x+1 by omega with h|h|h
  · obtain ⟨k,rfl⟩ := h
    exact ⟨0,by decide,by decide,by omega,3*k^3,by ring⟩
  · obtain ⟨k,hk⟩ := h
    rw [show x=3*k+1 by omega]
    exact ⟨1,by decide,by decide,by omega,3*k^3+3*k^2+k,by ring⟩
  · obtain ⟨k,hk⟩ := h
    rw [show x=3*k-1 by omega]
    exact ⟨-1,by decide,by decide,by omega,3*k^3-3*k^2+k,by ring⟩

def good (x : ℤ) : Prop := ¬3 ∣ x+1

theorem two {a b c : ℤ} (h : 9 ∣ a^3+b^3+c^3-2) :
    good a ∧ good b ∧ good c := by
  obtain ⟨x,hx⟩ := representative a
  obtain ⟨y,hy⟩ := representative b
  obtain ⟨z,hz⟩ := representative c
  unfold good
  omega

private theorem sole {a b c : ℤ} (h : 9 ∣ a^3+b^3+c^3-1)
    (hn : ¬good a) : 3 ∣ b-1 ∧ 3 ∣ c-1 := by
  obtain ⟨x,hx⟩ := representative a
  obtain ⟨y,hy⟩ := representative b
  obtain ⟨z,hz⟩ := representative c
  unfold good at hn
  omega

private theorem neighbor {a b c u v : ℤ} (h : 9 ∣ a^3+b^3+c^3-1)
    (hu : 3 ∣ u-1) (hv : 3 ∣ v-1)
    (hb : good (b+u)) (hc : good (c+v)) : 3 ∣ a-1 := by
  obtain ⟨x,hx⟩ := representative a
  obtain ⟨y,hy⟩ := representative b
  obtain ⟨z,hz⟩ := representative c
  unfold good at hb hc
  omega

theorem first_good {a b c x y z r s t : ℤ}
    (ha : 9 ∣ a^3+b^3+c^3-1) (hx : 9 ∣ x^3+y^3+z^3-1)
    (hr : 9 ∣ r^3+s^3+t^3-1)
    (hby : good (y+b)) (hcz : good (z+c))
    (hbs : good (s+b)) (hct : good (t+c)) (hxr : good (x+r)) :
    good a := by
  by_contra hn
  obtain ⟨hb,hc⟩ := sole ha hn
  have i := neighbor hx hb hc hby hcz
  have j := neighbor hr hb hc hbs hct
  unfold good at hxr
  omega

def basis (a b c : ℤ) : Prop :=
  (3 ∣ a-1 ∧ 3 ∣ b ∧ 3 ∣ c) ∨
  (3 ∣ a ∧ 3 ∣ b-1 ∧ 3 ∣ c) ∨
  (3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c-1)

theorem standard {a b c x y z r s t : ℤ}
    (ha : 9 ∣ a^3+b^3+c^3-1) (hx : 9 ∣ x^3+y^3+z^3-1)
    (hr : 9 ∣ r^3+s^3+t^3-1)
    (hax : 9 ∣ (x+a)^3+(y+b)^3+(z+c)^3-2)
    (har : 9 ∣ (r+a)^3+(s+b)^3+(t+c)^3-2)
    (hxr : 9 ∣ (x+r)^3+(y+s)^3+(z+t)^3-2) :
    basis a b c := by
  obtain ⟨xa,yb,zc⟩ := two hax
  obtain ⟨ra,sb,tc⟩ := two har
  obtain ⟨xr,ys,zt⟩ := two hxr
  have i := first_good ha hx hr yb zc sb tc xr
  have j := first_good (a:=b) (b:=c) (c:=a) (x:=y) (y:=z) (z:=x)
    (r:=s) (s:=t) (t:=r) (by omega) (by omega) (by omega) zc xa tc ra ys
  have k := first_good (a:=c) (b:=a) (c:=b) (x:=z) (y:=x) (z:=y)
    (r:=t) (s:=r) (t:=s) (by omega) (by omega) (by omega) xa yb ra sb zt
  obtain ⟨d,hd⟩ := representative a
  obtain ⟨e,he⟩ := representative b
  obtain ⟨f,hf⟩ := representative c
  unfold good at i j k
  unfold basis
  clear xa yb zc ra sb tc xr ys zt hx hr hax har hxr
  omega

theorem distinct {a b c x y z : ℤ}
    (h : basis a b c) (hp : 9 ∣ (x+a)^3+(y+b)^3+(z+c)^3-2) :
    ¬(3 ∣ a-x ∧ 3 ∣ b-y ∧ 3 ∣ c-z) := by
  have ht := two hp
  unfold good at ht
  unfold basis at h
  omega

#print axioms standard
#print axioms distinct
#print axioms two
#print axioms first_good

end ThreeCubesResearch.RegDegree
