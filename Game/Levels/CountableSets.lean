import Game.Levels.CountableSets.L01_CountableDef
import Game.Levels.CountableSets.L02_FinCountable
import Game.Levels.CountableSets.L03_CountableOfInj
import Game.Levels.CountableSets.L04_SubsetCountable
import Game.Levels.CountableSets.L05_CountablyInfiniteDef
import Game.Levels.CountableSets.L06_CountableInfinite
import Game.Levels.CountableSets.L07_CountablyInfiniteCountable
import Game.Levels.CountableSets.L08_CountableIff
import Game.Levels.CountableSets.L09_RankNonneg
import Game.Levels.CountableSets.L10_RankExample
import Game.Levels.CountableSets.L11_RankCast
import Game.Levels.CountableSets.L12_RankZInj
import Game.Levels.CountableSets.L13_RankInj
import Game.Levels.CountableSets.L14_RankEven
import Game.Levels.CountableSets.L15_RankOdd
import Game.Levels.CountableSets.L16_RankSurj
import Game.Levels.CountableSets.L17_Integers
import Game.Levels.CountableSets.L18_TriExample
import Game.Levels.CountableSets.L19_TriStep
import Game.Levels.CountableSets.L20_TriTwice
import Game.Levels.CountableSets.L21_TriMono
import Game.Levels.CountableSets.L22_DiagExample
import Game.Levels.CountableSets.L23_DiagSeparated
import Game.Levels.CountableSets.L24_DiagSame
import Game.Levels.CountableSets.L25_DiagInj
import Game.Levels.CountableSets.L26_DiagNextRow
import Game.Levels.CountableSets.L27_DiagNextWithin
import Game.Levels.CountableSets.L28_DiagSurjStep
import Game.Levels.CountableSets.L29_DiagSurj
import Game.Levels.CountableSets.L30_Pairs
import Game.Levels.CountableSets.L31_FirstIndexSpec
import Game.Levels.CountableSets.L32_FirstIndexMin
import Game.Levels.CountableSets.L33_FirstIndexInj
import Game.Levels.CountableSets.L34_EnumCountable
import Game.Levels.CountableSets.L35_RangeCountable
import Game.Levels.CountableSets.L36_EnumIff
import Game.Levels.CountableSets.L37_EmptyNoEnum
import Game.Levels.CountableSets.L38_PosRatCast
import Game.Levels.CountableSets.L39_RatNumPos
import Game.Levels.CountableSets.L40_PosFractionSurj
import Game.Levels.CountableSets.L41_PosRatCountable
import Game.Levels.CountableSets.L42_FractionSurj
import Game.Levels.CountableSets.L43_RatCountable
import Game.Levels.CountableSets.L44_NatRatInj
import Game.Levels.CountableSets.L45_RatInfinite
import Game.Levels.CountableSets.L46_RatDense
import Game.Levels.CountableSets.L47_CountableUnion
import Game.Levels.CountableSets.L48_UnionMap
import Game.Levels.CountableSets.L49_Block3Inj
import Game.Levels.CountableSets.L50_Block3Surj
import Game.Levels.CountableSets.L51_Block3CountablyInfinite
import Game.Levels.CountableSets.L52_DenRow
import Game.Levels.CountableSets.L53_DenUnion
import Game.Levels.CountableSets.L54_RationalsByDenominator
import Game.Levels.CountableSets.L55_CommonEnum
import Game.Levels.CountableSets.L56_CommonCountable

World "CountableSets"
Title "第19回　可算集合"
Introduction "
整数も、有理数も、自然数で一つずつ番号を付けられるでしょうか。有理数はどんな二つの間にも別の有理数があるのに、どうやって漏れなく並べられるのでしょう。

第18回の濃度の比較を使い、番号を付ける単射と、番号から元を読み出す全射を行き来します。対角線に沿って二つの番号を一つにまとめ、最後に分母ごとに並べた有理数を二通りの方法で数えます。

第17・30・56問には紙で考える課題があります。入力例と違う証人を選んだときは、その後のヒントが表示されない場合があります。
"
Conclusion "
### 番号を付ける向きと読み出す向き
異なる元に異なる自然数を割り当てる単射があれば、有限の場合も含めて可算です。非空なら、逆向きに重複を許す列挙を作ることもできます。列挙からは最初に現れる位置を取ると、重複のない番号に戻せます。空の型には自然数を入力する写像がありません。

### 対角線で二つの番号を一つにする
成分の和が s の対角線は三角数 `T(s)` から始まります。第一成分の分だけ先へ進むと、組ごとに異なる番号が得られます。対角線の途中でも末尾でも次の番号に進めるので、すべての自然数を使い切ります。

### 有理数の稠密性と可算性
分子と正の分母の組から、すべての有理数に届きます。逆に自然数を有理数の中へ埋め込めるので、有理数は可算無限です。大小の順では二点の間に必ず別の点がありますが、番号の順に並べるときは大小の順を保つ必要がありません。

### 分母ごとに選ぶもの
第47・54問の可算和の議論では、各行に番号付けが存在することから、一斉に番号付けを選ぶところで可算選択を使います。第55・56問では、一つの整数の列をどの行にも使うことでこの選択を省きました。

### 排中律と古典的選択
第24問では `by_contra` と `by_cases` で排中律を使います。ここで比べるのは自然数なので、等号と大小の判定からも排中律を得られます。一方、第31・32問の `Nat.find` には任意の型の等号を判定するために古典論理を使いました。第6・45・51問や第17・30問の対応では `Equiv.ofBijective` が古典的選択を使います。第56問も今回の整数の逆写像を通じて `Classical.choice` に依存します。これは行ごとの可算選択を省けるという数学上の工夫と区別してください。

第20回では、どんな列挙を作っても漏れが生じる例を調べます。
"
