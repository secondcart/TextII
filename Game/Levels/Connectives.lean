import Game.Levels.Connectives.L01_NotDefinition
import Game.Levels.Connectives.L02_Inside
import Game.Levels.Connectives.L03_AndToOr
import Game.Levels.Connectives.L04_OrCases
import Game.Levels.Connectives.L05_InclusiveOr
import Game.Levels.Connectives.L06_ByCases
import Game.Levels.Connectives.L07_DeMorganAnd
import Game.Levels.Connectives.L08_DeMorganOr
import Game.Levels.Connectives.L09_TruthTable
import Game.Levels.Connectives.L10_OutsideInterval
import Game.Levels.Connectives.L11_TwoDifferentNegations
import Game.Levels.Connectives.L12_ExerciseAnd
import Game.Levels.Connectives.L13_ExerciseOr
import Game.Levels.Connectives.L14_ExerciseNotOr
import Game.Levels.Connectives.L15_ExerciseNotAnd
import Game.Levels.Connectives.L16_Distributivity

World "Connectives"
Title "第2回　否定・連言・選言"
Introduction "
「二つとも正しいわけではない」と「どちらも正しくない」は、同じ意味でしょうか。

P だけが真のときに、二つの文を読み比べてみましょう。第1回で扱った命題を `∧`（かつ）と `∨`（または）でつなぎ、`¬`（否定）がどこまでかかるかを括弧で表します。数学の「または」は両方が成り立つ場合も含みます。

連言を示すときや、仮定の選言で場合を分けるときには、ゴールが二つになることがあります。Typewriter では `·` や `case` を付けずに、先頭から一手ずつ進めてください。

第12〜16問には、クリア後に紙で考える課題があります。[第2回の解説](https://github.com/secondcart/TextII/blob/main/docs/world02.md) で「紙の課題の解答例を開く」を押すと確認できます。
"
Conclusion "
### 否定の範囲

P だけが真なら、`¬ (P ∧ Q)` は真で、`¬ (P ∨ Q)` は偽です。「両方が成り立つわけではない」ときにも、一方は成り立つことがあります。「どちらも成り立たない」なら `¬ P ∧ ¬ Q` です。

### 仮定をどう使うか

`P ∧ Q` があれば両方の証明を取り出せます。`P ∨ Q` があれば、どちらからでも同じ結論を導けるかを調べます。`¬ P` は `P → False` なので、P の証明を渡せば矛盾が得られます。

### 場合分けと排中律

第6問の `by_cases hp : P` は、任意の P について `P ∨ ¬ P` とする排中律を使います。第7問で連言の否定から二つの否定の選言を導くときと、第9問で真理値表の各行を調べるときに使いました。第10・15問でも第7問の定理を使っています。

第8問の `rcases` は、すでにある選言の両方の場合を調べるので、排中律は要りません。次の第3回「含意と同値」では、仮定から結論を導く向きを調べます。
"
