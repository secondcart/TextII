import Game.Topics.Implications

World "Implications"
Level 17
Title "確認問題 R2.3：偽の仮定から何が言えるか"

Introduction "
P を「2は奇数」、Q を「3は偶数」とします。P → Q、Q、¬ P ∨ Q の真偽を先に考えましょう。P → Q が真だから Q が真、という推論には何が欠けているでしょうか。Leanでは含意と結論の否定を同時に証明します。
"

/-- 確認問題 R2.3：偽の仮定から何が言えるか。表示された命題を証明してください。 -/
Statement : (Odd (2 : ℤ) → Even (3 : ℤ)) ∧ ¬ Even (3 : ℤ) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で含意と結論の否定を別々に証明します。"
  constructor
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [TextII.impAsOr]` で含意を選言に書き換えます。"
  rw [TextII.impAsOr]
  Hint "2は奇数でないので  で左側を選びます。"
  Hint (hidden := true) "2は奇数でないので `left` で左側を選びます。"
  left
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Int.odd_iff]` で奇数を余りの条件にします。"
  rw [Int.odd_iff]
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "`norm_num` で2の余りを確認します。"
  norm_num
  Hint "次のゴールです。 で偶数を余りの条件にします。"
  Hint (hidden := true) "次のゴールです。`rw [Int.even_iff]` で偶数を余りの条件にします。"
  rw [Int.even_iff]
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "`norm_num` で3の余りを確認します。"
  norm_num

NewTheorem Int.odd_iff

Conclusion "
P → Q は真、Q は偽、¬ P ∨ Q は真です。Q を導くために欠けているのは P の証明です。今回学んだ含意・同値・対偶・必要十分条件を、自分の言葉でも説明してください。
"
