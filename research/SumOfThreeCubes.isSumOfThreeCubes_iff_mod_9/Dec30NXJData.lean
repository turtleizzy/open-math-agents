import Dec30NXJUnit

/-! Integrality after specializing the parameter at a large multiple of the signed level. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Seven

def t (w : ℤ) := -4096^2*w
def p (w : ℤ) := -4*t w
def q (w : ℤ) := Q (t w)
def h (w : ℤ) := 1-t w

structure UnitAt (w u k : ℤ) : Prop where
  hw : w%9=7
  hu : 27*u=1-4096*w*P (t w)
  hk : 27*k=K (t w)
  u9 : u%9=1
  k9 : k%9=5

theorem residues (r : ℤ) :
    243 ∣ K (9*r+2)-135 ∧ 243 ∣ T (9*r+2)-4096*27 := by
  constructor
  · refine ⟨1541061046 + 228164990248*r + 15858726769728*r^2
     + 688123448470080*r^3 + 20908576303648704*r^4 + 472991664116339712*r^5 + 8267708360765915136*r^6
     + 114376314202956472320*r^7 + 1272239200360968118272*r^8 + 11494359372199862992896*r^9 + 84840030549999577202688*r^10
     + 512663314171325319217152*r^11 + 2532663499975469708083200*r^12 + 10177231666910645515714560*r^13 + 32952561272173145968607232*r^14
     + 84680664817802722947366912*r^15 + 168723027023901479204290560*r^16 + 251296566829221947369324544*r^17 + 263299038387393429258633216*r^18
     + 173100879141334219235524608*r^19 + 53720962492138205969645568*r^20,?_⟩
    unfold K
    ring
  refine ⟨-35884968448 - 5370746023680*r - 378416392555392*r^2
     - 16697621752665408*r^3 - 517767395400836352*r^4 - 12000718588945061376*r^5 - 215882637832561545216*r^6
     - 3089102989773636255744*r^7 - 35744656475408356933632*r^8 - 338156353706627709665280*r^9 - 2633415023376185282002944*r^10
     - 16939769461577331884163072*r^11 - 90040106200315582576852992*r^12 - 394384714025358266927677440*r^13 - 1414797191558797593220743168*r^14
     - 4114242222276027350620569600*r^15 - 9546248195940917310809702400*r^16 - 17255593192922261150830166016*r^17 - 23415044207221473601954775040*r^18
     - 22437455334216390693321965568*r^19 - 13537682548018827904350683136*r^20 - 3867909299433950829814480896*r^21,?_⟩
  unfold T P
  ring

variable {w u k : ℤ}

theorem at_level (hw : w%9=7) : ∃ u k : ℤ, UnitAt w u k := by
  have e : t w=9*(t w/9)+2 := by unfold t;omega
  obtain ⟨i,j⟩ := residues (t w/9)
  rw [← e] at i j
  obtain ⟨v,r⟩ := i
  have c : IsCoprime (243:ℤ) 4096 := ⟨-1989,118,by decide⟩
  have g : 243 ∣ 1-4096*w*P (t w)-27 := by
    apply c.dvd_of_dvd_mul_left
    rw [show 4096*(1-4096*w*P (t w)-27)=T (t w)-4096*27 by unfold T t;ring]
    exact j
  obtain ⟨f,y⟩ := g
  exact ⟨1+9*f,5+9*v,hw,by omega,by omega,by omega,by omega⟩

theorem UnitAt.det (i : UnitAt w u k) :
    4096*u*(4096*u+q w^2*k)+q w*p w^3*k^2=4096 := by
  have a : T (t w)=27*(4096*u) := by
    unfold T
    rw [show 27*(4096*u)=4096*(27*u) by ring,i.hu]
    unfold t
    ring
  have b := unit (t w)
  rw [a,←i.hk] at b
  unfold p q
  apply mul_left_cancel₀ (show (27:ℤ)^2≠0 by decide)
  linear_combination b

#print axioms at_level
#print axioms UnitAt.det
end Toric.Seven

end ThreeCubesResearch.NX
