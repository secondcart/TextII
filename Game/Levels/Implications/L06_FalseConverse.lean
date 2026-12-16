import Game.Topics.Implications

World "Implications"
Level 6
Title "反例：逆は真とは限らない"

Introduction "
4の倍数ならば偶数ですが、その逆は一般に偽です。n = 2 は偶数なのに4の倍数ではありません。裏も同じ反例で偽になります。
"

/-- 反例：逆は真とは限らない。表示された命題を証明してください。 -/
Statement : ¬ (∀ n : ℤ, Even n → 4 ∣ n) := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で全称命題を仮定し、False を示す方針にします。"
  intro h
  Hint (strict := true) "2 = 1 + 1 です。 で偶数の証人を与えます。"
  Hint (hidden := true) "2 = 1 + 1 です。`have he : Even (2 : ℤ) := ⟨1, rfl⟩` で偶数の証人を与えます。"
  have he : Even (2 : ℤ) := ⟨1, rfl⟩
  Hint (strict := true) "は Even 2 → 4 ∣ 2 です。 とします。"
  Hint (hidden := true) "`{h} 2` は Even 2 → 4 ∣ 2 です。`have h4 : (4 : ℤ) ∣ 2 := {h} 2 {he}` とします。"
  have h4 : (4 : ℤ) ∣ 2 := h 2 he
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "`norm_num at {h4}` で矛盾を示します。"
  norm_num at h4

Conclusion "
元の命題の真偽と逆の真偽は一般に独立です。`have` には既存の証明を項として与えられます。今回はネストした tactic ブロックを使わずに補助命題を作りました。
"
