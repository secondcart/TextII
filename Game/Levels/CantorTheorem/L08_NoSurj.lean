import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 8
Title "冪集合への全射は存在しない"

Introduction "
第7問で見つけた「必ず漏れる集合」に、全射の定義を使うとどうなるでしょうか。

`α` が有限でも無限でも、元が一つもなくても同じ議論ができます。第4〜7問と同じく、排中律も仮定しません。
"

/-- 冪集合への全射は存在しない。 -/
Statement {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  Hint "すべての部分集合に原像があると仮定しましょう。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Branch
    have hpre := hf (TextII.cantorDiagonal f)
    Hint "{hpre} は対角集合に原像があるという主張です。原像を一つ取り出し、その像が対角集合に等しいことを使いましょう。"
    Hint (hidden := true) "入力例　`rcases {hpre} with ⟨d, hd⟩`"
    rcases hpre with ⟨d, hd⟩
  Hint (strict := true) "{hf} を対角集合に使うと、行番号と、その行が対角集合に等しいという証明を同時に取り出せます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} (TextII.cantorDiagonal {f}) with ⟨d, hd⟩`"
  rcases hf (TextII.cantorDiagonal f) with ⟨d, hd⟩
  Hint "第6問を {d} の行に使い、向きをそろえた {hd} と矛盾させます。"
  Hint (hidden := true) "入力例　`exact TextII.cantorDiagonalNe {f} {d} {hd}.symm`"
  exact TextII.cantorDiagonalNe f d hd.symm

NewTheorem TextII.cantorMissingRange

Conclusion "
### 紙の証明
`f : α → Set α` が全射なら、対角集合 `D` にも `f d = D` を満たす原像 `d` が存在します。対角集合の定義に代入すると `d ∈ D ↔ d ∉ D` となり、第5問に反します。原像は全射の仮定から取り出せるので、`α` の非空性も選択公理も要りません。

### 紙で考える課題
自然数を 0 から並べ、`f(n) = {m : ℕ | m > n}` とします。最初の三行を書き、対角集合 `D` を求めてください。どんな行番号 `n` に対しても `D ≠ f(n)` になる理由を、列 `n` の所属だけで説明しましょう。
"
