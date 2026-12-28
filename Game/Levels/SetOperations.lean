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
A と B の両方に入っている元は、和集合にも入るでしょうか。

第2回で学んだ「または」と「かつ」を、元の所属条件に使います。第6回の `ext` で集合の等号を元ごとの同値に直すと、De Morgan の法則や分配法則を集合の言葉で読めます。

補集合では、どの範囲から元を除くのかに注目してください。型全体を基準にしたときと、指定された集合 U を基準にしたときの違いを確かめましょう。

第11・13・18問には、クリア後に紙で考える課題があります。[第7回の解説](https://github.com/secondcart/TextII/blob/main/docs/world07.md) で「紙の課題の解答例を開く」を押すと確認できます。
"
Conclusion "
### 集合演算と論理

両方に属する元も和集合に入ります。和集合への所属は選言（∨）、共通部分への所属は連言（∧）です。差集合への所属は左側への所属と右側への非所属の連言、補集合への所属は元の集合への所属の否定（¬）です。外延性で集合の等号を元ごとの所属条件の同値に直し、これらの論理式を証明しました。

### 補集合の基準

型 α 全体に対する補集合と、任意の集合 U から A を除く相対補集合を区別しましょう。U が `Set.univ` なら二つは一致します。

### 排中律を使う箇所

第12・15・16・19問は、与えられた連言・選言を組み立てたり分けたりするだけで、排中律を必要としません。第13問の順方向は `by_cases`、第18問の順方向は `by_contra` で排中律を使います。第14・20問でも第2・7回の古典論理に依存する定理を再利用しました。

次に学べるのは第8回「集合族と添字」です。
"
