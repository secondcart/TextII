import Game.Topics.SetFamilies

World "SetFamilies"
Level 15
Title "正の自然数に関するArchimedes性"

Introduction "
Lean の自然数 `ℕ` は 0 から始まりますが、正の自然数は 1 から始まります。`TextII.PositiveIndex` は第4回の `TextII.PosNat` の別名です。集合族の添字という役割を明示するために同じ部分型に名前を付けています。

`exists_nat_gt` から得た自然数を一つ増やすと、値が 0 だった場合にも正の添字を作れます。前に学んだ `n.val` は画面では `↑n` と表示されます。実数への型変換も加えた `(n.val : ℝ)` は `↑↑n` と表示されます。内側の矢印は正の自然数から自然数への変換、外側は自然数から実数への変換です。
"

/-- 正の自然数に関するArchimedes性。 -/
Statement (x : ℝ) : ∃ n : TextII.PositiveIndex, x < (n.val : ℝ) := by
  Hint (strict := true) "まず x を超える自然数を取ります。この段階では 0 でも構いません。"
  Hint (hidden := true) (strict := true) "入力例　`rcases exists_nat_gt {x} with ⟨k, hk⟩`"
  rcases exists_nat_gt x with ⟨k, hk⟩
  Hint (strict := true) "見つけた自然数に 1 を足せば、もとの数が 0 でも正になります。正値性を用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hpos : 0 < {k} + 1 := Nat.zero_lt_succ {k}`"
  have hpos : 0 < k + 1 := Nat.zero_lt_succ k
  Hint "1 を足した値と正である証明から正の添字を作り、それを候補にします。"
  Hint (hidden := true) "入力例　`refine ⟨⟨{k} + 1, {hpos}⟩, ?_⟩`"
  refine ⟨⟨k + 1, hpos⟩, ?_⟩
  Hint "候補の値を取り出し、自然数に 1 を加えてから実数へ移した数と x を比較します。"
  Hint (hidden := true) "入力例　`change {x} < (({k} + 1 : ℕ) : ℝ)`"
  change x < ((k + 1 : ℕ) : ℝ)
  Hint "自然数の後者を実数に移すと、元の数を実数に移して 1 を足した形になります。"
  Hint (hidden := true) "入力例　`rw [Nat.cast_succ]`"
  rw [Nat.cast_succ]
  Hint "もとの自然数でも x を超えていたので、さらに 1 大きい値でも超えています。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewDefinition TextII.PositiveIndex
NewTheorem Nat.cast_succ

Conclusion "
### 証明を振り返る
x を超える自然数 k を取ると k+1 も x を超え、必ず正です。最初に得た k が 0 である場合も、この一工夫で正の添字を作れます。
"
