import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 33
Title "最初の番号を取る写像は単射"

Introduction "最初の番号を取る写像は単射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 最初の番号を取る写像は単射。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Function.Injective (TextII.firstIndex e he) := by
  Hint "二つの最初の番号が一致すると仮定します。"
  intro a b hab
  Hint "同じ番号に列挙写像を適用します。"
  have h := congrArg e hab
  Hint "それぞれ元の値に戻します。"
  rw [TextII.firstIndexSpec e he a, TextII.firstIndexSpec e he b] at h
  Hint "元の値が一致しました。"
  exact h

NewTheorem TextII.firstIndexMin

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
