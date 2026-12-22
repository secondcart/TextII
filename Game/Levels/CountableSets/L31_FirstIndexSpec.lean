import Game.Topics.CountableSets

open Set
open scoped Classical

World "CountableSets"
Level 31
Title "最初の番号に対応する値"

Introduction "
同じ値が何度も現れる列挙 `e : ℕ → α` から、各値に一つだけ番号を付けたいとします。`TextII.firstIndex e he a` は a が初めて現れる位置です。その位置を e に入れると何が返りますか。
"

/-- 最初の番号に対応する値。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) : e (TextII.firstIndex e he a) = a := by
  Hint "最初の位置を決めている `Nat.find` が見えるところまで定義を開きます。"
  Hint (hidden := true) "入力例　`unfold TextII.firstIndex`"
  unfold TextII.firstIndex
  Hint "最小の番号も指定された値を取ります。"
  Hint (hidden := true) "入力例　`exact Nat.find_spec ({he} {a})`"
  exact Nat.find_spec (he a)

NewDefinition TextII.firstIndex
NewTheorem Nat.find_spec TextII.pairsCountablyInfinite

Conclusion "
### 証明を振り返る
全射性 `he` から、`e n = a` となる n が存在します。`Nat.find_spec` は最小の番号も条件を満たすことを保証します。任意の型 α では等号の判定法が与えられていないので、ここでは `Nat.find` に必要な判定を古典論理で補っています。
"
