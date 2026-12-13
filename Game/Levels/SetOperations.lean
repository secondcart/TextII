import Game.Levels.SetOperations.L01_UnionDefinition
import Game.Levels.SetOperations.L02_InterDefinition
import Game.Levels.SetOperations.L03_UnionIntro
import Game.Levels.SetOperations.L04_InterIntro
import Game.Levels.SetOperations.L05_InterElim
import Game.Levels.SetOperations.L06_InterSubset
import Game.Levels.SetOperations.L07_SubsetUnion
import Game.Levels.SetOperations.L08_DiffDefinition
import Game.Levels.SetOperations.L09_DiffSubset
import Game.Levels.SetOperations.L10_ComplDefinition
import Game.Levels.SetOperations.L11_UnivDiff
import Game.Levels.SetOperations.L12_RelativeDeMorganUnion
import Game.Levels.SetOperations.L13_RelativeDeMorganInter
import Game.Levels.SetOperations.L14_ComplementLaws
import Game.Levels.SetOperations.L15_InterDistribUnion
import Game.Levels.SetOperations.L16_UnionDistribInter
import Game.Levels.SetOperations.L17_SymDiffDefinition
import Game.Levels.SetOperations.L18_SymDiffEmpty
import Game.Levels.SetOperations.L19_ExerciseDifference
import Game.Levels.SetOperations.L20_ExerciseReuse

World "SetOperations"
Title "集合演算"
Introduction "
### 第7回：集合演算
和集合・共通部分・差集合・補集合・対称差を扱います。第2回の論理記号、第6回の外延性がつながります。集合の等号は ext で所属条件の同値に変換しましょう。
第1〜11問は定義と基本包含、第12〜14問は De Morgan の法則、第15〜16問は分配法則、第17〜18問は対称差、第19〜20問は演習7.4と別解です。
Typewriter では一手ずつ実行します。複数のゴールは先頭から順に証明します。教科書と同様、任意の全体集合 U に関する補集合を考えるときは差集合を使います。
"
Conclusion "
第7回をクリアしました。集合演算を所属条件へ展開し、論理の証明に帰着できるようにしましょう。次のテーマは集合族と添字です（この版には未収録）。
"
