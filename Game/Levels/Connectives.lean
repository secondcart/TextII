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
### 第2回：否定・連言・選言
第1回で学んだ命題と命題関数を使い、論理記号の意味を学びます。

- 第1〜5問：否定の定義、連言・選言の構成と分解、数学の「または」
- 第6〜9問：場合分け、De Morgan の法則、真理値表
- 第10〜11問：開区間の外側と、否定の範囲を取り違えた推論への反例
- 第12〜15問：偶数と倍数を題材にした演習
- 第16問：分配法則と真理値表

`¬ P` は `P → False` です。`P ∧ Q` は両方が真、`P ∨ Q` は少なくとも一方が真であることを表します。「両方が成り立つ」を否定するのと、「どちらも成り立たない」と言うのとでは、何が違うでしょうか。

Typewriter では `·` や `case` を使わず、先頭のゴールから順番に一手ずつ証明します。ヒントの変数名は実際の画面に合わせてください。

第12〜16問には紙で考える課題があります。日本語での読み方や真理値表は、まず自分で書いてみましょう。ゲームへの入力は不要です。[第2回の解説](https://github.com/secondcart/TextII/blob/main/docs/world02.md) で「紙の課題の解答例を開く」を押すと答えを確認できます。
"
Conclusion "
`¬ (P ∧ Q)` は「両方が成り立つわけではない」、`¬ (P ∨ Q)` は「どちらも成り立たない」と読めます。`P` だけが真のとき、どちらの式が真になるかを確かめましょう。

第7問の `by_cases` と第8問の `rcases` はどちらも場合分けに使いました。何を根拠に場合を分けたか、説明してみましょう。

次に学べるのは第3回「含意と同値」です。
"
