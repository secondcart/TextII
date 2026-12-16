import Game.Topics.CountableSets

open Set
open scoped Classical

World "CountableSets"
Level 32
Title "最初の番号の最小性"

Introduction "
同じ値が何度も現れる列挙から単射を作るには、各値が最初に現れる番号を選びます。値の存在と最小性を区別しましょう。

ここで示すのは `TextII.firstIndex e he a ≤ n` です。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 最初の番号の最小性。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) (n : ℕ) (hn : e n = a) : TextII.firstIndex e he a ≤ n := by
  Hint (strict := true) "使われている関数の定義を開き、条件を読み取ります。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.firstIndex`"
  unfold TextII.firstIndex
  Hint (strict := true) "条件を満たす任意の番号は最初の番号以上です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Nat.find_min' ({he} {a}) {hn}`"
  exact Nat.find_min' (he a) hn

NewTheorem Nat.find_min' TextII.firstIndexSpec

Conclusion "
### 証明を振り返る
y が現れる番号のうち最小のものを選んだので、y が現れるほかのどの番号と比べてもそれ以下です。ここで自然数の整列性を使います。
"
