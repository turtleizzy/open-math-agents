import Dec30NXSample
import Mathlib.Combinatorics.Nullstellensatz

/-! Total degree twelve for the nonvanishing condition, with the two cubics related by conjugation. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual MvPolynomial

set_option maxHeartbeats 2000000

abbrev Poly := MvPolynomial (Fin 6) Eis

section
variable {a b : Poly} {i j : ℕ}

private theorem ps (ha : a.totalDegree ≤ i) (hb : b.totalDegree ≤ i) :
    (a+b).totalDegree ≤ i := (totalDegree_add _ _).trans (max_le ha hb)

private theorem pd (ha : a.totalDegree ≤ i) (hb : b.totalDegree ≤ i) :
    (a-b).totalDegree ≤ i := (totalDegree_sub _ _).trans (max_le ha hb)

private theorem pm (ha : a.totalDegree ≤ i) (hb : b.totalDegree ≤ j) :
    (a*b).totalDegree ≤ i+j := (totalDegree_mul _ _).trans (Nat.add_le_add ha hb)

private theorem pq (ha : a.totalDegree ≤ i) :
    (a^2).totalDegree ≤ i+i := by rw [sq]; exact pm ha ha

private theorem pc (a : Eis) : (C a : Poly).totalDegree ≤ 0 := (totalDegree_C _).le

def Degree (p : Vec Poly) (d : ℕ) :=
  p.r.totalDegree ≤ d ∧ p.s.totalDegree ≤ d ∧ p.t.totalDegree ≤ d

theorem Degree.prod {p q : Vec Poly} (hp : Degree p i) (hq : Degree q j) (n : Eis) :
    Degree (mul (C n) p q) (i+j) := by
  obtain ⟨r,s,t⟩ := hp
  obtain ⟨u,v,w⟩ := hq
  refine ⟨?_,?_,?_⟩
  · exact ps (pm r u)
      (show (C n*(p.s*q.t+p.t*q.s)).totalDegree ≤ i+j by
        simpa only [Nat.zero_add] using pm (pc n) (ps (pm s w) (pm t v)))
  · exact ps (ps (pm r v) (pm s u)) (pm (by simpa only [Nat.zero_add] using pm (pc n) t) w)
  · exact ps (ps (pm r w) (pm s v)) (pm t u)

theorem Degree.adjugate {p : Vec Poly} (hp : Degree p i) (n : Eis) :
    Degree (adj (C n) p) (i+i) := by
  obtain ⟨r,s,t⟩ := hp
  have ns : (C n*p.s).totalDegree ≤ i := by simpa only [Nat.zero_add] using pm (pc n) s
  have nt : (C n*p.t^2).totalDegree ≤ i+i := by
    simpa only [Nat.zero_add] using pm (pc n) (pq t)
  exact ⟨pd (pq r) (pm ns t),pd nt (pm r s),pd (pq s) (pm r t)⟩

theorem Degree.front {p q : Vec Poly} (hp : Degree p 1) (hq : Degree q 1)
    (w t x b d n : Eis) :
    Degree (clip (C w) (C t) (C x) (C b) (C d) (block (C n) p q)) 3 := by
  obtain ⟨r,s,u⟩ := hp.prod (hq.adjugate n) n
  have wx := pm (pm (pc w) (pc x)) u
  have tx := pm (pm (pc t) (pc x)) s
  have wx₂ := pm (pm (pc w) (pq (pc x))) u
  have h₁ := pm (pc d) (pd s wx)
  have h₂ := pm (pm (pc b) (pc d)) u
  have h₃ := ps (ps r tx) wx₂
  exact ⟨h₁,h₂,h₃⟩

theorem Degree.visible_le {p q : Vec Poly} (hp : Degree p 1) (hq : Degree q 1)
    (w t x b d n : Eis) :
    (visible (C w) (C t) (C x) (C b) (C d) (C n) p q).totalDegree ≤ 12 := by
  obtain ⟨u,v,w₁⟩ := hp.front hq w t x b d n
  obtain ⟨r,s,w₂⟩ := hq.front hp t w x d b n
  have one : (1:Poly).totalDegree ≤ 0 := totalDegree_one.le
  exact pm (ps (pm (pm (pd one (pc w)) w₁) s) (pm (pm (pd one (pc t)) w₂) v))
    (ps (ps (pm w₁ w₂) (pm (pm (pc w) u) s)) (pm (pm (pc t) r) v))

end

#print axioms Degree.prod
#print axioms Degree.adjugate
#print axioms Degree.visible_le

end ThreeCubesResearch.NX
