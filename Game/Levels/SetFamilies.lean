import Game.Levels.SetFamilies.L01_SingletonFamily
import Game.Levels.SetFamilies.L02_UnionMembership
import Game.Levels.SetFamilies.L03_InterMembership
import Game.Levels.SetFamilies.L04_UnionIntro
import Game.Levels.SetFamilies.L05_UnionElim
import Game.Levels.SetFamilies.L06_InterIntro
import Game.Levels.SetFamilies.L07_InterElim
import Game.Levels.SetFamilies.L08_SubsetUnion
import Game.Levels.SetFamilies.L09_InterSubset
import Game.Levels.SetFamilies.L10_EmptyUnion
import Game.Levels.SetFamilies.L11_EmptyInter
import Game.Levels.SetFamilies.L12_RelativeEmptyUnion
import Game.Levels.SetFamilies.L13_RelativeEmptyInter
import Game.Levels.SetFamilies.L14_Archimedean
import Game.Levels.SetFamilies.L15_PositiveIndexGt
import Game.Levels.SetFamilies.L16_IndexCastPos
import Game.Levels.SetFamilies.L17_RadiusPos
import Game.Levels.SetFamilies.L18_RadiusLt
import Game.Levels.SetFamilies.L19_CenteredOpenInter
import Game.Levels.SetFamilies.L20_PositiveOpenInter
import Game.Levels.SetFamilies.L21_ComplUnion
import Game.Levels.SetFamilies.L22_ComplInter
import Game.Levels.SetFamilies.L23_RelativeComplUnion
import Game.Levels.SetFamilies.L24_RelativeComplInter
import Game.Levels.SetFamilies.L25_ClosedUnion
import Game.Levels.SetFamilies.L26_RayInter
import Game.Levels.SetFamilies.L27_ReuseCompl

World "SetFamilies"
Title "集合族と添字"
Introduction "
### 第8回：集合族と添字
集合族 A : ι → Set α を扱います。和集合への所属は存在量化、共通部分への所属は全称量化です。第4回の量化記号と第7回の集合演算を組み合わせます。
第1〜9問は集合族の定義と基本包含、第10〜13問は空の添字型と全体集合、第14〜20問は Archimedes 性と開区間、第21〜24問は無限個の De Morgan の法則、第25〜27問は章末演習と補充演習です。
Typewriterでは一手ずつ実行し、複数のゴールは先頭から順に解きます。教科書の正の自然数には既習の PosNat の別名 PositiveIndex を使います。
"
Conclusion "
第8回をクリアしました。和集合を存在量化、共通部分を全称量化として読み、Archimedes 性で添字を選べるようにしましょう。次は第9回「冪集合と直積」に進みましょう。
"
