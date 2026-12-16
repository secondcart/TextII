import GameApi

/-! 教材中で使う型、構成子と基本操作。独立した経路では、その経路での初出時に解禁する。 -/

/-- `Bool` は `true` と `false` の二つの値を持つ型です。命題 P を判定して得た値 `decide P` と、P 自身やその証明を区別しましょう。 -/
DefinitionDoc Bool as "Bool"

/-- `true` は判定の結果が「はい」のときの値です。命題 `True` の証明を求められたら、使うのは `True.intro` です。 -/
DefinitionDoc Bool.true as "Bool.true" insert "true"

/-- `false` は判定の結果が「いいえ」のときの値です。`b = false` は等式という命題で、`false` 自体は値です。 -/
DefinitionDoc Bool.false as "Bool.false" insert "false"

/-- `hp : P` と `hq : Q` を合わせて `And.intro hp hq : P ∧ Q` を作れます。ゴールが連言なら `exact ⟨hp, hq⟩` とも書けます。 -/
DefinitionDoc And.intro as "And.intro"

/-- `Set α` は α の元からなる集合の型です。`A : Set α` と `x : α` に対して `x ∈ A` は命題です。例えば `∀ x ∈ A, P x` は `∀ x, x ∈ A → P x` の略です。 -/
DefinitionDoc Set as "Set"

/-- `Trans.trans` は中間の元を介して二つの関係をつなぎます。例えば `x ≤ y` と `y < z` をつなぎたいときは、結果が `x < z` になる規則を Lean が探します。等式だけをつなぐときは `h.trans k` も使えます。 -/
DefinitionDoc Trans.trans as "Trans.trans"

/-- 同じ推移的な関係で a から b、b から c へ進めるとき、`_root_.trans` は a から c への証明を作ります。等式なら `h.trans k` で中間の項をつなげます。 -/
TheoremDoc «trans» as "trans" insert "_root_.trans"

/-- `x : {a : α // P a}` には値と条件の証明があります。値だけを使うときは `x.val`、条件を使うときは `x.property` と書きます。部分型の等式 h から `congrArg Subtype.val h` で値の等式が得られます。 -/
DefinitionDoc Subtype.val as "Subtype.val"

/-- `max a b` は a と b の大きいほうです。`le_max_left a b` と `le_max_right a b` により、a と b はともにこの値以下です。二つの条件を同時に満たす出発点が必要なときに使えます。 -/
DefinitionDoc Max.max as "Max.max" insert "max"

/-- `Nat.lcm m n` は自然数 m と n の最小公倍数です。ある数が両方の倍数であることと、最小公倍数の倍数であることは同値です。 -/
DefinitionDoc Nat.lcm as "Nat.lcm"

/-- `Fin n` の元は 0 以上 n 未満の自然数とその範囲の証明です。`i.val` が番号、`i.isLt` が上端を含まないという証明です。 -/
DefinitionDoc Fin as "Fin"

/-- `[Fintype α]` があると、α の元をすべて集めた有限集合を使えます。`Fintype.card α` はその要素数です。 -/
DefinitionDoc Fintype as "Fintype"

/-- `i : Fin 0` があれば `i.val < 0` が成り立つはずなので矛盾します。`Fin.elim0 i` を使えば、そのような i から任意の型の項を作れます。 -/
DefinitionDoc Fin.elim0 as "Fin.elim0"

/-- `Real.sqrt y` は y が非負なら、その非負の平方根です。`hy : 0 ≤ y` を使うと `Real.sq_sqrt hy` により平方が y に戻ります。Lean では負の入力に対する値は 0 です。 -/
DefinitionDoc Real.sqrt as "Real.sqrt"

/-- 恒等写像 `id` は入力をそのまま返します。`id x` は x と定義上等しく、`id` を合成のいずれの側に置いても写像の値は変わりません。 -/
DefinitionDoc id as "id"

/-- `Nonempty α` は α に少なくとも一つ元があるという命題です。具体的な元 a があれば `⟨a⟩` で示せます。集合 S に元があることは `S.Nonempty` とも表します。 -/
DefinitionDoc Nonempty as "Nonempty"

/-- `Finite α` は α の元が有限個であるという命題です。番号付けが存在することを表し、どの番号付けを使うかは指定しません。 -/
DefinitionDoc Finite as "Finite"

/-- `Nat.succ n` は自然数 n の次の数 n + 1 です。例えば `h : m = n` に `congrArg Nat.succ h` を使うと、両辺の後続も等しいと分かります。 -/
DefinitionDoc Nat.succ as "Nat.succ"

/-- `Infinite α` は α が有限ではないことを表します。例えば真部分集合と全単射を持てば、有限集合の要素数に関する性質と矛盾します。 -/
DefinitionDoc Infinite as "Infinite"

/-- `Equiv.refl α` は α の恒等写像と、その逆も恒等写像であるという情報をまとめた全単射です。α と α が等濃であることを示す証人にできます。 -/
DefinitionDoc Equiv.refl as "Equiv.refl"

/-- `Empty` は元を一つも持たない型です。`Set Empty` には空集合という元があります。元のない型と、その型の部分集合全体とを区別しましょう。 -/
DefinitionDoc Empty as "Empty"

/-- `i : Empty` という仮定がある状況は起こりません。`fun i => Empty.elim i` と書くと、空の型から任意の型への写像を定義できます。 -/
DefinitionDoc Empty.elim as "Empty.elim"

/-- `Fin.cases x c` は添字 0 に x を、後続の添字 `i.succ` に `c i` を対応させます。有限個の選択を先頭と残りに分けて組み立てられます。 -/
DefinitionDoc Fin.cases as "Fin.cases"

/-- `h : ∃ n : ℕ, P n` があり、P が判定可能なら、`Nat.find h` は P を満たす最小の自然数です。`Nat.find_spec h` で P が成り立つことを取り出せます。 -/
DefinitionDoc Nat.find as "Nat.find"

/-- `x ∈ Set.Ioc a b` は `a < x ∧ x ≤ b` と同じ意味です。左の端は含まず、右の端を含みます。 -/
DefinitionDoc Set.Ioc as "Set.Ioc"

/-- `u ∈ upperBounds S` は S のどの元 x に対しても `x ≤ u` であることです。上限は、この上界全体の中で最小の元です。 -/
DefinitionDoc upperBounds as "upperBounds"

/-- `List α` は α の元を順に並べた有限列の型です。空列は `[]`、列 l の先頭に a を付けた列は `a :: l` です。順序や重複も記録します。 -/
DefinitionDoc List as "List"

/-- `false = true` や `true = false` という等式 h は不可能です。`Bool.noConfusion h` は、二つの異なる値が等しいと仮定したときの矛盾を取り出します。 -/
DefinitionDoc Bool.noConfusion as "Bool.noConfusion"
