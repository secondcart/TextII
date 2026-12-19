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
Title "第7回　集合演算"
Introduction "
### 第7回：集合演算
和集合・共通部分・差集合・補集合・対称差を扱います。第2回の論理記号、第6回の外延性がつながります。集合の等号は `ext` で所属条件の同値に変換しましょう。
第1〜11問は定義と基本包含、第12〜14問は De Morgan の法則、第15〜16問は分配法則、第17〜18問は対称差、第19〜20問は差集合を取る順序と、入れ子になった集合を除く等式の証明です。
Typewriter では一手ずつ実行します。複数のゴールは先頭から順に証明します。任意の全体集合 U に関する補集合を考えるときは差集合を使います。
"
Conclusion "
### 集合演算と論理

和集合への所属は選言（∨）、共通部分への所属は連言（∧）です。差集合への所属は左側への所属と右側への非所属の連言、補集合への所属は元の集合への所属の否定（¬）です。外延性で集合の等号を元ごとの所属条件の同値に直し、これらの論理式を証明しました。

### 補集合の基準

型 α 全体に対する補集合と、任意の集合 U から A を除く相対補集合を区別しましょう。U が `Set.univ` なら二つは一致します。

### 排中律を使う箇所

第12・15・16・19問は、与えられた連言・選言を組み立てたり分けたりするだけで、排中律を必要としません。第13問の順方向は `by_cases`、第18問の順方向は `by_contra` で排中律を使います。第14・20問でも第2・7回の古典論理に依存する定理を再利用しました。

次に学べるのは第8回「集合族と添字」です。
"
