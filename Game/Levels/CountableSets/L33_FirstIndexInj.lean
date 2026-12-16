import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 33
Title "最初の番号を取る写像は単射"

Introduction "
同じ値が何度も現れる列挙から単射を作るには、各値が最初に現れる番号を選びます。値の存在と最小性を区別しましょう。

途中で `e (TextII.firstIndex e he a) = e (TextII.firstIndex e he b)` が分かると、どの条件に使えるでしょうか。
"

/-- 最初の番号を取る写像は単射。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Function.Injective (TextII.firstIndex e he) := by
  Hint (strict := true) "二つの最初の番号が一致すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "同じ番号に列挙写像を適用します。途中で使う `{e} (TextII.firstIndex {e} {he} {a}) = {e} (TextII.firstIndex {e} {he} {b})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h := congrArg {e} {hab}`"
  have h := congrArg e hab
  Hint (strict := true) "それぞれ元の値に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.firstIndexSpec {e} {he} {a}, TextII.firstIndexSpec {e} {he} {b}] at {h}`"
  rw [TextII.firstIndexSpec e he a, TextII.firstIndexSpec e he b] at h
  Hint (strict := true) "目標は `{a} = {b}` です。元の値が一致しました。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}`"
  exact h

NewTheorem TextII.firstIndexMin

Conclusion "
### 証明を振り返る
二つの値が同じ最初の番号を持てば、その番号での列挙の値にどちらも等しくなります。重複を許した列挙から単射が得られました。
"
