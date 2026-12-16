import Game.Levels.ZFCAxioms.L01_Extensional
import Game.Levels.ZFCAxioms.L02_SetExt
import Game.Levels.ZFCAxioms.L03_EmptyUnique
import Game.Levels.ZFCAxioms.L04_PairMembers
import Game.Levels.ZFCAxioms.L05_SingletonExists
import Game.Levels.ZFCAxioms.L06_UnionForward
import Game.Levels.ZFCAxioms.L07_UnionBackward
import Game.Levels.ZFCAxioms.L08_UnionExists
import Game.Levels.ZFCAxioms.L09_SubsetRefl
import Game.Levels.ZFCAxioms.L10_SelfInPower
import Game.Levels.ZFCAxioms.L11_TypedSeparation
import Game.Levels.ZFCAxioms.L12_SeparationSubset
import Game.Levels.ZFCAxioms.L13_SeparationRussell
import Game.Levels.ZFCAxioms.L14_InterExists
import Game.Levels.ZFCAxioms.L15_DiffExists
import Game.Levels.ZFCAxioms.L16_EmptyFromSep
import Game.Levels.ZFCAxioms.L17_IdentityUnique
import Game.Levels.ZFCAxioms.L18_IdentityOn
import Game.Levels.ZFCAxioms.L19_IdentityReplacement
import Game.Levels.ZFCAxioms.L20_TypedImage
import Game.Levels.ZFCAxioms.L21_SuccessorMem
import Game.Levels.ZFCAxioms.L22_InfinityEmpty
import Game.Levels.ZFCAxioms.L23_InfinitySuccessor
import Game.Levels.ZFCAxioms.L24_EmptyViaInfinitySep
import Game.Levels.ZFCAxioms.L25_EmptyExistsUnique
import Game.Levels.ZFCAxioms.L26_FoundationWitness
import Game.Levels.ZFCAxioms.L27_NoSelfMembership
import Game.Levels.ZFCAxioms.L28_NoTwoCycle
import Game.Levels.ZFCAxioms.L29_NoCycleExists
import Game.Levels.ZFCAxioms.L30_FoundationNoInternalPred
import Game.Levels.ZFCAxioms.L31_DescendingRangePred
import Game.Levels.ZFCAxioms.L32_NoDescending
import Game.Levels.ZFCAxioms.L33_ChooseOne
import Game.Levels.ZFCAxioms.L34_ChooseAll
import Game.Levels.ZFCAxioms.L35_ExplicitChoice

World "ZFCAxioms"
Title "第23回　ZFCの公理を眺める"
Introduction "
公理を仮定として明記し、集合の存在・一意性と正則性を学びます。 ここでは所属を表す関係と必要な公理をそのつど仮定します。Lean の型理論の中に ZFC のモデル全体を構成する課題ではありません。
"
Conclusion "
分出の出発点や正則性を使う集合を自分で指定できれば、公理の役割が見えてきます。

次に学べるのは第25回「自然数を集合から作る」です。
"
