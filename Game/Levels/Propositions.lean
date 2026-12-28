import Game.Levels.Propositions.L01_TrueArithmetic
import Game.Levels.Propositions.L02_FalseEven
import Game.Levels.Propositions.L03_PropAndBool
import Game.Levels.Propositions.L04_PrimeCounterexample
import Game.Levels.Propositions.L05_PredicateAtValue
import Game.Levels.Propositions.L06_DifferentInputs
import Game.Levels.Propositions.L07_FixedVariable
import Game.Levels.Propositions.L08_UniversalPredicate
import Game.Levels.Propositions.L09_FreeAndBound
import Game.Levels.Propositions.L10_RenameBound
import Game.Levels.Propositions.L11_VariableCapture
import Game.Levels.Propositions.L12_PropositionalVariables
import Game.Levels.Propositions.L13_PredicateVariables
import Game.Levels.Propositions.L14_PrimeEleven
import Game.Levels.Propositions.L15_PositiveSquarePlusOne
import Game.Levels.Propositions.L16_RationalWitness

World "Propositions"
Title "第1回　命題と真理値"
Introduction "
「x の平方は 1 より大きい」は、x に何を入れても真でしょうか。

まず x に 3 を入れたときと 1 を入れたときを比べてみましょう。数を受け取って命題を返す関数を**命題関数**といいます。`x : ℝ` と宣言したときの `x ^ 2 > 1` と、`∀ x : ℝ, x ^ 2 > 1` のように「すべての実数」と書いた文を読み比べます。

前作 TextI の `intro` や `exact` も復習します。画面の `⊢` の右にあるゴールを読み、Typewriter に一手ずつ入力しましょう。複数のゴールがあるときは先頭から進めます。

第3・14・15・16問には、クリア後に紙で考える課題があります。ゲームへの入力は不要です。まず自分の言葉で書いてみましょう。[第1回の解説](https://github.com/secondcart/TextII/blob/main/docs/world01.md) で「紙の課題の解答例を開く」を押すと確認できます。
"
Conclusion "
### 命題と命題関数

`P : ℝ → Prop` に実数を一つ渡すと、命題ができます。第6問の「平方が 1 より大きい」は 3 なら真、1 なら偽です。`P : Prop` と書いた場合は、P 自体が一つの命題です。

### 変数の範囲

`∃ x : ℝ, x > y` で x は `∃` に束縛され、y は自由です。第9〜11問で見たように、x を別の名前に替えるときに y と同じ名前を使うと、比べる相手まで変わってしまいます。

### 証明と判定

`2 + 3 = 5` は証明する命題で、`decide ((2 : ℕ) + 3 = 5)` の値は `Bool` の `true` です。第3・14問の `decide` は、具体的に計算できる判定を使いました。この回の解答では、任意の命題 P について `P ∨ ¬ P` とする排中律で場合を分けていません。

次の第2回「否定・連言・選言」では、命題をつないだり否定したりして、どの条件が必要かを考えます。
"
