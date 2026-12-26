import OnceTotal
import BloomTotal
import Bloom.LeafProfile

namespace Bloom.Results
open Complexity Bridge.TapeSpace Spatial Spatial.Solid Dilate
open Search (Mode)
open ConvexUnfolding.SectionE.RegisteredPairMaps
noncomputable section

theorem theorem_one :
    ∃ b : Angular.Supplied 70,
      integerVertices b.drawing ∧ b.drawing.solid.Net ∧
      faceCount b.drawing.solid = 71 ∧ b.drawing.vertices.length = 138 ∧ b.sequence.length = 71 ∧
      b.drawing.solid.Paused b.index b.whenPaused
        (time.rest (folded 70)) (time.rest (flat 70)) 71 ∧
      oneInterruptionIsOptimal b.drawing.solid ∧
      (∀ mode, ¬Target.Wins b.drawing mode) ∧
      ∀ l k, sequential b.drawing.solid l k → 1 ≤ k :=
  example_71

theorem theorem_two (mode : Mode) :
    ∀ A : Language, InNP A →
      PolyRed A (integerOnceLanguage mode) ∧ PolyRed A (onceLanguage mode) :=
  fun A h => ⟨integer_once_hard mode A h,once_hard mode A h⟩

theorem theorem_three (mode : Mode) :
    Target.CompleteLanguage (Target.integerLanguage mode) ∧
    Target.CompleteLanguage (Target.language mode) :=
  ⟨Target.integerLanguage_complete mode,Target.language_complete mode⟩

theorem input_checks :
    InPSPACE Target.integerWord ∧ InPSPACE Target.validWord :=
  ⟨Target.integerWord_space,Target.validWord_space⟩

theorem reject_invalid (mode : Mode) (w : Word) :
    (¬Target.validWord w →
      ¬Target.language mode w ∧ ¬onceLanguage mode w) ∧
    (¬Target.integerWord w →
      ¬Target.integerLanguage mode w ∧ ¬integerOnceLanguage mode w) := by
  constructor
  · intro bad
    constructor
    · rintro ⟨n,d,e,_⟩
      exact bad ⟨n,d,e⟩
    rintro ⟨n,d,e,_⟩
    exact bad ⟨n,d,e⟩
  intro bad
  constructor
  · rintro ⟨n,d,i,e,_⟩
    exact bad ⟨n,d,i,e⟩
  rintro ⟨n,d,e,i,_⟩
  exact bad ⟨n,d,i,e⟩

theorem shortest_blooming_output (A : Language) (space : InPSPACE A) :
    ∃ f g : Word → Word, PolyTime f ∧ PolyTime g ∧
      ∀ w, ∃ n, ∃ b : Angular.Supplied n,
        b.drawing.word = f w ∧ Plan.label b.index b.stop b.sequence = g w ∧
        integerVertices b.drawing ∧ b.drawing.solid.Net ∧
        b.optimal ∧ b.sequence.length = n+1 ∧
        b.drawing.solid.Paused b.index b.whenPaused
          (time.rest (folded n)) (time.rest (flat n)) (n+1) ∧
        oneInterruptionIsOptimal b.drawing.solid ∧ atLeastThreeTurns b.drawing.solid b.index ∧
        ∀ mode, (A w ↔ Target.integerLanguage mode (f w)) ∧
          (A w ↔ Target.language mode (f w)) := by
  obtain ⟨u,t,r⟩ := common_reduction A space
  refine ⟨_,_,firstWord_polyTime.comp t,secondWord_polyTime.comp t,fun w => ?_⟩
  obtain ⟨n,b,e,i,net,o,len,pause,opt,turns,k⟩ := r w
  refine ⟨n,b,?_,?_,i,net,o,len,pause,opt,turns,fun mode => ?_⟩
  · rw [Function.comp_apply,← e,Angular.Supplied.word,firstWord_pair]
  · rw [Function.comp_apply,← e,Angular.Supplied.word,secondWord_pair]
  rw [Function.comp_apply,← e,Angular.Supplied.word,firstWord_pair,
    Target.integerLanguage_iff mode b.drawing i,Target.language_iff]
  exact ⟨k mode,k mode⟩

def simpleWithSevenHingeLeavesAndSixCutLeaves {n : Nat} (d : Solid (n+16)) : Prop :=
  (∀ p, d.vertex p → ∃ fs : List (Fin (n+17)), fs.Nodup ∧ fs.length = 3 ∧
    ∀ f, d.onFace f p ↔ f ∈ fs) ∧
  (∃ fs : List (Fin (n+17)), fs.Nodup ∧ fs.length = 7 ∧
    ∀ f, Pattern.Leaf d.tree f ↔ f ∈ fs) ∧
  (∃ vs : List V, vs.Nodup ∧ vs.length = 6 ∧
    ∀ p, (∃! q, Plan.Cut d p q) ↔ p ∈ vs) ∧
  Pattern.threeBranches d.tree ∧ d.tree = Pattern.tree n

open Pattern in
private theorem shape_bounds {n : Nat} {d : Solid (n+16)} (s : Plan.Shape (n:=n) d) :
    simpleWithSevenHingeLeavesAndSixCutLeaves d := by
  have image (fs : List (Face n)) (f : Fin (n+17)) :
      f ∈ fs.map number ↔ face f ∈ fs := by
    constructor
    · intro h
      obtain ⟨j,h,rfl⟩ := List.mem_map.mp h
      simpa
    exact fun h => List.mem_map.mpr ⟨face f,h,number_face _⟩
  refine ⟨?_,?_,?_,s.fixed.symm ▸ three_branches n,s.fixed⟩
  · intro p hp
    obtain ⟨fs,u,v,h⟩ := s.simple p hp
    refine ⟨fs.map number,u.map number_injective,by simpa,fun f => ?_⟩
    rw [image,← h,number_face]
  · obtain ⟨nd,len,h⟩ := s.seven_leaves
    refine ⟨(leaves n).map number,nd.map number_injective,by simpa,fun f => ?_⟩
    rw [image,← h,number_face]
  obtain ⟨xs,nd,len,mem⟩ := CutLeaves.six n s.positive
  have cover (p : V) (hp : d.vertex p) : ∃ x ∈ vertices n, s.atVertex x = p :=
    List.mem_map.mp ((s.complete p).mpr hp)
  have listed (x) (hx : x ∈ xs) := ((mem x).mp hx).1
  refine ⟨xs.map s.atVertex,nd.map_on (fun x hx y hy => s.distinct x (listed x hx) y
    (listed y hy)),by simpa,?_⟩
  intro p
  constructor
  · rintro ⟨q,e,t⟩
    obtain ⟨x,hx,rfl⟩ := cover p e.1
    obtain ⟨y,hy,rfl⟩ := cover q e.2.1
    refine List.mem_map.mpr ⟨x,(mem x).mpr ⟨hx,y,(s.cut_iff hx hy).mp e,?_⟩,rfl⟩
    intro z hz
    exact s.distinct z hz.1.2.1 y hy (t _ ((s.cut_iff hx hz.1.2.1).mpr hz))
  intro h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨a,y,e,t⟩ := (mem x).mp hx
  refine ⟨s.atVertex y,(s.cut_iff a e.1.2.1).mpr e,?_⟩
  intro q eq
  obtain ⟨z,hz,rfl⟩ := cover q eq.2.1
  exact congrArg s.atVertex (t z ((s.cut_iff a hz).mp eq))

theorem once_hard_with_bounded_leaves (A : Language) (h : InNP A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ n, ∃ d : Target.Drawing (n+16),
      d.word = f w ∧ integerVertices d ∧ d.solid.Net ∧
      simpleWithSevenHingeLeavesAndSixCutLeaves d.solid ∧
      ∀ mode, (A w ↔ integerOnceLanguage mode (f w)) ∧ (A w ↔ onceLanguage mode (f w)) := by
  obtain ⟨f,p,k⟩ := Once.reduction A h
  obtain ⟨g,q,scale⟩ := grid_machine
  refine ⟨_,q.comp p,fun w => ?_⟩
  obtain ⟨n,b,e,s,a⟩ := k w
  obtain ⟨u⟩ := integral_shape b s
  let d := grid b.drawing
  have eq : d.word = (g ∘ f) w := (scale b.drawing).symm.trans (congrArg g e)
  have i := grid_vertices b.drawing
  refine ⟨n,d,eq,i,d.promise.2,shape_bounds u,fun mode => ?_⟩
  rw [← eq,integerOnceLanguage_iff,and_iff_right i,onceLanguage_iff]
  change (A w ↔ Once.Wins (grid b.drawing) mode) ∧ (A w ↔ Once.Wins (grid b.drawing) mode)
  unfold Once.Wins
  rw [grid_legal]
  exact ⟨a mode,a mode⟩

theorem uninterrupted_hard_with_bounded_leaves (A : Language) (h : InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ n, ∃ d : Target.Drawing (n+16),
      d.word = f w ∧ integerVertices d ∧ d.solid.Net ∧
      simpleWithSevenHingeLeavesAndSixCutLeaves d.solid ∧
      ∀ mode, (A w ↔ Target.integerLanguage mode (f w)) ∧ (A w ↔ Target.language mode (f w)) := by
  obtain ⟨f,p,k⟩ := integer_blooming_reduction A h
  refine ⟨_,firstWord_polyTime.comp p,fun w => ?_⟩
  obtain ⟨n,b,e,i,_,⟨s⟩,_,a⟩ := k w
  have eq : b.drawing.word = (firstWord ∘ f) w := by
    rw [Function.comp_apply,← e,Angular.Supplied.word,firstWord_pair]
  refine ⟨n,b.drawing,eq,i,b.drawing.promise.2,shape_bounds s,fun mode => ?_⟩
  rw [← eq,Target.integerLanguage_iff mode b.drawing i,Target.language_iff]
  exact ⟨a mode,a mode⟩

end
end Bloom.Results
