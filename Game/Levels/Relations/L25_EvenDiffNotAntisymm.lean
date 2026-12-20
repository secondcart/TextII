import Game.Topics.Relations

World "Relations"
Level 25
Title "差が偶数となる関係：反対称性の反例"

Introduction "
第24問で、差が偶数なら順序を入れ替えても関係が保たれると分かりました。両向きに関係する二つの整数は、必ず同じ数でしょうか。
"

/-- 差が偶数となる関係：反対称性の反例。 -/
Statement : ¬ TextII.RelAntisymm TextII.evenDiff := by
  Hint "反対称性を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "反対称性の仮定 {h} を開き、等号を導くために必要な二方向を確認します。"
  Hint (hidden := true) "入力例　`unfold TextII.RelAntisymm at {h}`"
  unfold TextII.RelAntisymm at h
  Hint (strict := true) "差が偶数になる異なる整数を選べますか。まず一方向の差を調べましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩`"
  have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩
  Hint (strict := true) "選んだ組を入れ替えたときの差も、偶数だと示せますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩`"
  have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩
  Hint (strict := true) "反対称性 {h} に両方向の証明を渡すと、どのような等号が従いますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : (0 : ℤ) = 2 := {h} 0 2 {h02} {h20}`"
  have hbad : (0 : ℤ) = 2 := h 0 2 h02 h20
  Hint "異なる整数が等しいという結論を、数値計算で否定しましょう。"
  Hint (hidden := true) "入力例　`norm_num at {hbad}`"
  norm_num at hbad

NewTheorem TextII.evenDiffSymm

Conclusion "
### 紙の証明
例えば 0 と 2 を取ります。差は一方が −2、他方が 2 なので、両方向の関係が成り立ちます。しかし 0 と 2 は等しくないので反対称性が破れます。
"
