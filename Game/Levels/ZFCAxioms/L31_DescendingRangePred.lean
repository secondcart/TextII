import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 31
Title "無限降下：列の値全体の内部に先行元が存在する"

Introduction "無限降下：列の値全体の内部に先行元が存在する。どの仮定が必要かを確認しながら証明しましょう。"

/-- 無限降下：列の値全体の内部に先行元が存在する。 -/
Statement {U : Type*} (E : U → U → Prop) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (X : U) (hX : ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := by
  Hint "値全体 X の任意の元 x を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "x が列の第 n 項に等しいことを得ます。"
  Hint (hidden := true) "入力例：`rcases (hX x).mp hx with ⟨n, hn⟩`。変数名は画面に合わせてください。"
  rcases (hX x).mp hx with ⟨n, hn⟩
  Hint "次の項を先行元として選びます。"
  Hint (hidden := true) "入力例：`refine ⟨s (n + 1), ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨s (n + 1), ?_, ?_⟩
  Hint "次の項も X に属します。"
  Hint (hidden := true) "入力例：`exact (hX (s (n + 1))).mpr ⟨n + 1, rfl⟩`。変数名は画面に合わせてください。"
  exact (hX (s (n + 1))).mpr ⟨n + 1, rfl⟩
  Hint "x を第 n 項に書き換えます。"
  Hint (hidden := true) "入力例：`rw [hn]`。変数名は画面に合わせてください。"
  rw [hn]
  Hint "列が所属関係で下り続けるという仮定を使います。"
  Hint (hidden := true) "入力例：`exact hStep n`。変数名は画面に合わせてください。"
  exact hStep n


Conclusion "無限降下：列の値全体の内部に先行元が存在するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 値全体 X の任意の元 x を取ります。 Lean：`intro x hx`\n2. 仮定を分解し、必要な証人や条件を取り出す。 x が列の第 n 項に等しいことを得ます。 Lean：`rcases (hX x).mp hx with ⟨n, hn⟩`\n3. 現在のゴールに対応する証明操作を行う。 次の項を先行元として選びます。 Lean：`refine ⟨s (n + 1), ?_, ?_⟩`\n4. 得られた証明を現在の結論に適用する。 次の項も X に属します。 Lean：`exact (hX (s (n + 1))).mpr ⟨n + 1, rfl⟩`\n5. 等式または同値を用いて書き換える。 x を第 n 項に書き換えます。 Lean：`rw [hn]`\n6. 得られた証明を現在の結論に適用する。 列が所属関係で下り続けるという仮定を使います。 Lean：`exact hStep n`"
