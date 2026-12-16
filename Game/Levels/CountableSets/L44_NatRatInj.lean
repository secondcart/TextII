import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 44
Title "自然数から有理数への単射"

Introduction "自然数から有理数への単射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 自然数から有理数への単射。 -/
Statement : Function.Injective (fun n : ℕ => (n : ℚ)) := by
  Hint "有理数として等しい二つの自然数を取ります。"
  Hint (hidden := true) "入力例：`intro a b h`。変数名は画面に合わせてください。"
  intro a b h
  Hint "写像を適用した等号を、有理数への型変換が等しいという形に直します。 と入力しましょう。"
  Hint (hidden := true) "写像を適用した等号を、有理数への型変換が等しいという形に直します。`change (a : ℚ) = (b : ℚ) at h` と入力しましょう。"
  change (a : ℚ) = (b : ℚ) at h
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`exact_mod_cast h` で有理数への型変換を取り除き、自然数の等号を示します。"
  exact_mod_cast h

NewTheorem TextII.rationalsCountable

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 有理数として等しい二つの自然数を取ります。 Lean：`intro a b h`\n2. 定義上等しい具体的な式に読み替える。 Lean：`change (a : ℚ) = (b : ℚ) at h`\n3. 現在のゴールに対応する証明操作を行う。 Lean：`exact_mod_cast h`"
