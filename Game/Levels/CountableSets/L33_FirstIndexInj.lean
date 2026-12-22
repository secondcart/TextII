import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 33
Title "最初の番号を取る写像は単射"

Introduction "
二つの値が同じ位置に初めて現れたとします。その位置の値を読み直せば、第31問と第32問のどちらを使って二つの値が等しいと分かりますか。
"

/-- 最初の番号を取る写像は単射。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Function.Injective (TextII.firstIndex e he) := by
  Hint "二つの最初の番号が一致すると仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "同じ番号に列挙写像を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have h := congrArg {e} {hab}`"
  have h := congrArg e hab
  Hint "それぞれ元の値に戻します。"
  Hint (hidden := true) "入力例　`rw [TextII.firstIndexSpec {e} {he} {a}, TextII.firstIndexSpec {e} {he} {b}] at {h}`"
  rw [TextII.firstIndexSpec e he a, TextII.firstIndexSpec e he b] at h
  Hint "目標は `{a} = {b}` です。元の値が一致しました。"
  Hint (hidden := true) "入力例　`exact {h}`"
  exact h

NewTheorem TextII.firstIndexMin

Conclusion "
### 証明を振り返る
番号の等号の両辺に e を作用させ、第31問で元の値に戻します。最小性を使わずに単射性が従いました。各値に決まった出現位置を一つずつ対応させれば、同じ議論ができます。
"
