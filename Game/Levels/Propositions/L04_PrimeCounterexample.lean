import Game.Topics.Propositions

World "Propositions"
Level 4
Title "反例：「すべての素数は奇数である」を否定する"

Introduction "
素数は1より大きく、正の約数が1と自分自身だけの自然数です。2は素数ですが奇数ではありません。
`Nat.Prime n` は n が素数、`Odd n` は n が奇数という命題です。自然数の奇数は `n = 2 * k + 1`（k は自然数）と表せます。
全称命題の偽性は、一つの反例で示せます。今回は2を使いましょう。`Nat.prime_two` は2の素数性を証明する既知の定理です。
"

/-- 反例：「すべての素数は奇数である」を否定する。表示された命題を証明してください。 -/
Statement : ¬ (∀ n : ℕ, Nat.Prime n → Odd n) := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` ですべての素数が奇数だと仮定します。"
  intro h
  Hint (strict := true) "と1行で入力して、2の素数性を確認します。"
  Hint (hidden := true) "`have hp : Nat.Prime 2 := by exact Nat.prime_two` と1行で入力して、2の素数性を確認します。"
  have hp : Nat.Prime 2 := by exact Nat.prime_two
  Hint (strict := true) "仮定  に2と  を与えます。 と書きましょう。"
  Hint (hidden := true) "仮定 `{h}` に2と `{hp}` を与えます。`have ho : Odd (2 : ℕ) := {h} 2 {hp}` と書きましょう。"
  have ho : Odd (2 : ℕ) := h 2 hp
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {ho} with ⟨k, hk⟩` で奇数の定義から自然数 k と等式を得ます。"
  rcases ho with ⟨k, hk⟩
  Hint "2 = 2 * k + 1 は自然数 k では不可能です。 で矛盾を示します。"
  Hint (hidden := true) "2 = 2 * k + 1 は自然数 k では不可能です。`omega` で矛盾を示します。"
  omega

NewTactic «have» exact
NewTheorem Nat.prime_two
NewDefinition Odd Nat.Prime

Conclusion "
すべての素数が奇数だと仮定すると、素数2も奇数になるはずです。しかし2は偶数であり奇数ではありません。よって元の全称命題は偽です。
`h 2 hp` は、全称命題の対象を2に指定して、含意の仮定である素数性の証明を渡す操作です。`have` は得た証明に名前を付けます。
"
