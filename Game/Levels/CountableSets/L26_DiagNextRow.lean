import Game.Doc.Support
import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 26
Title "全射性：次の対角線へ"

Introduction "
第二成分が 0 になると、その対角線は終わります。末尾 (a, 0) の次に新しい対角線の先頭 (0, a + 1) を置くと、番号はちょうど 1 増えるでしょうか。
"

/-- 全射性：次の対角線へ。 -/
Statement (a k : ℕ) (h : TextII.diagCode (a, 0) = k) : TextII.diagCode (0, a + 1) = k + 1 := by
  Hint "今の対角線の末尾と次の対角線の先頭を比べます。両方で番号の定義を開き、0 との足し算を消しましょう。"
  Hint (hidden := true) "入力例　`simp only [TextII.diagCode, Nat.add_zero, Nat.zero_add] at {h} ⊢`"
  simp only [TextII.diagCode, Nat.add_zero, Nat.zero_add] at h ⊢
  Hint "次の対角線の開始番号を、今の開始番号と対角線の長さの和に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.tri]`"
  rw [TextII.tri]
  Hint "末尾は開始番号から {a} 個進んだ位置です。その次の番号との差を確かめましょう。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.diagInj Nat.zero_add Nat.add_zero

Conclusion "
### 証明を振り返る
末尾は `T(a) + a`、次の先頭は `T(a + 1)` です。三角数の再帰式を一度使うと差が 1 だと分かります。`at h ⊢` で仮定 h とゴールを同時に整理しました。
"
