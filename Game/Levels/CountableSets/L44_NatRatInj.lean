import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 44
Title "自然数から有理数への単射"

Introduction "自然数から有理数への単射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 自然数から有理数への単射。 -/
Statement : Function.Injective (fun n : ℕ => (n : ℚ)) := by
  Hint "有理数として等しい二つの自然数を取ります。"
  intro a b h
  Hint "写像を適用した等号を、有理数への型変換が等しいという形に直します。`change (a : ℚ) = (b : ℚ) at h` と入力しましょう。"
  change (a : ℚ) = (b : ℚ) at h
  Hint "`exact_mod_cast h` で有理数への型変換を取り除き、自然数の等号を示します。"
  exact_mod_cast h

NewTheorem TextII.rationalsCountable

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
