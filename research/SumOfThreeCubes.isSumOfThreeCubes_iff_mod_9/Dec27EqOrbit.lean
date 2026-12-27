import Dec27EqSupport

/-! The whole quadratic family is obtained on a single integral similarity class at every signed level. -/
namespace ThreeCubesResearch.EqualTests
open Matrix Dec26GCMatrix

open CRSplit

def Orbit (n : ℤ) :=
  ∃ (U : Mat) (a b c : ℤ), Row n 1 U ∧ Family a b c ∧
    ∀ h : ℤ, ∃ G I : Mat, I*G=1 ∧ G*I=1 ∧ Row n (test a b h) (G*U*I)

theorem orbit_seed (j u : ℤ) : Orbit (base j^3+rad j*(3*u-2)) := by
  refine ⟨seed j u,_,_,_,progression j u,family j,fun h => ?_⟩
  exact ⟨_,_,(inv_g _ _).1,(inv_g _ _).2,move_seed j u h⟩

theorem orbit_even (u : ℤ) : Orbit (-6*(u+1)) := by
  refine ⟨evenSeed u,_,_,_,even_progression u,family_even,fun h => ?_⟩
  exact ⟨_,_,(inv_g _ _).1,(inv_g _ _).2,move_even u h⟩

theorem orbit (n : ℤ) : Orbit n := by
  by_cases h : n%3=1
  · have e : base 0^3+rad 0*(3*((n+2)/3)-2)=n := by
      norm_num [base,rad]
      omega
    exact e ▸ orbit_seed 0 ((n+2)/3)
  by_cases h' : n%3=2
  · have e : base 1^3+rad 1*(3*((n+10)/3)-2)=n := by
      norm_num [base,rad]
      omega
    exact e ▸ orbit_seed 1 ((n+10)/3)
  by_cases h6 : n%6=0
  · have e : -6*((-n/6-1)+1)=n := by omega
    exact e ▸ orbit_even (-n/6-1)
  have e (k : ℤ) :
      base (9*k+5)^3+rad (9*k+5)*(3*oddParameter k-2)=6*k+3 := by
    unfold base rad oddParameter
    ring
  have hn := (e (n/6)).trans (show 6*(n/6)+3=n by omega)
  exact hn ▸ orbit_seed (9*(n/6)+5) (oddParameter (n/6))

theorem orbit_moduli (n : ℤ) :
    ∃ (U : Mat) (a b : ℤ), Row n 1 U ∧
      (∀ h : ℤ, h^2 < test a b h ∧
        ∃ G I : Mat, I*G=1 ∧ G*I=1 ∧ Row n (test a b h) (G*U*I)) ∧
      ∀ m L : ℤ, Split m ↔ ∃ h : ℤ, m ∣ test a b h ∧ L < test a b h := by
  obtain ⟨U,a,b,c,hu,u,f⟩ := orbit n
  exact ⟨U,a,b,hu,fun h => ⟨u.grow h,f h⟩,u.moduli⟩

#print axioms orbit
#print axioms orbit_moduli

end ThreeCubesResearch.EqualTests
