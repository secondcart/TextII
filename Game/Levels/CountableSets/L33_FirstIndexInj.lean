import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 33
Title "最初の番号を取る写像は単射"

Introduction "最初の番号を取る写像は単射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 最初の番号を取る写像は単射。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Function.Injective (TextII.firstIndex e he) := by
  Hint "二つの最初の番号が一致すると仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint (strict := true) "同じ番号に列挙写像を適用します。"
  Hint (hidden := true) "入力例：`have h := congrArg e hab`。変数名は画面に合わせてください。"
  have h := congrArg e hab
  Hint "それぞれ元の値に戻します。"
  Hint (hidden := true) "入力例：`rw [TextII.firstIndexSpec e he a, TextII.firstIndexSpec e he b] at h`。変数名は画面に合わせてください。"
  rw [TextII.firstIndexSpec e he a, TextII.firstIndexSpec e he b] at h
  Hint "元の値が一致しました。"
  Hint (hidden := true) "入力例：`exact h`。変数名は画面に合わせてください。"
  exact h

NewTheorem TextII.firstIndexMin

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの最初の番号が一致すると仮定します。 Lean：`intro a b hab`\n2. 後で利用する中間結果を証明する。 同じ番号に列挙写像を適用します。 Lean：`have h := congrArg e hab`\n3. 等式または同値を用いて書き換える。 それぞれ元の値に戻します。 Lean：`rw [TextII.firstIndexSpec e he a, TextII.firstIndexSpec e he b] at h`\n4. 得られた証明を現在の結論に適用する。 元の値が一致しました。 Lean：`exact h`"
