import Game.Topics.Quantifiers

World "Quantifiers"
Level 23
Title "発展：自然数には最大元がない"

Introduction "
第22問で作った否定文は真です。正の自然数は値と正である証明の組なので、n+1 を選ぶには正であることも示します。
"

/-- 発展：自然数には最大元がない。表示された命題を証明してください。 -/
Statement : ∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val := by
  Hint "`intro n` で正の自然数を固定します。"
  intro n
  Hint "`have hm : 0 < {n}.val + 1 := Nat.zero_lt_succ {n}.val` で次の自然数の正性を示します。"
  have hm : 0 < n.val + 1 := Nat.zero_lt_succ n.val
  Hint "`refine ⟨⟨{n}.val + 1, {hm}⟩, ?_⟩` で正の自然数を証人として選びます。"
  refine ⟨⟨n.val + 1, hm⟩, ?_⟩
  Hint "`change {n}.val + 1 > {n}.val` で部分型の値の比較に直します。"
  change n.val + 1 > n.val
  Hint "`omega` で自然数の不等式を証明します。"
  omega

NewTheorem Nat.zero_lt_succ

Conclusion "
内側の ⟨値, 証明⟩ は部分型の元、外側の ⟨証人, 証明⟩ は存在命題を作ります。
"
