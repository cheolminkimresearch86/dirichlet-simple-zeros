module

public import W10CGLSignPCells00
public import W10CGLSignPCells01
public import W10CGLSignPCells02
public import W10CGLSignPCells03
public import W10CGLSignPCells04
public import W10CGLSignPCells05
public import W10CGLSignPCells06
public import W10CGLSignPCells07
public import W10CGLSignPCells08
public import W10CGLSignPCells09
public import W10CGLSignPCells10
public import W10CGLSignPCells11
public import W10CGLSignPCells12
public import W10CGLData
public import W8BernsteinCheck

public section

namespace W10CGL
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open W8Bernstein W10CGL.CellsP
theorem P_positive (x : ℝ) (hx : 0 ≤ x) : 0 < eval PCoeffs x := by
  by_cases h32 : x * 1 < 42
  · by_cases h16 : x * 1 < 14
    · by_cases h8 : x * 2 < 19
      · by_cases h4 : x * 4 < 30
        · by_cases h2 : x * 1 < 7
          · by_cases h1 : x * 1 < 6
            · by_cases h0 : x * 1 < 4
              · exact positive_interval 0 4 1 (by decide) leaf0 (by push_cast; linarith only [hx]) (by push_cast; linarith only [h0])
              · exact positive_interval 4 6 1 (by decide) leaf1 (by push_cast; linarith only [h0]) (by push_cast; linarith only [h1])
            · exact positive_interval 6 7 1 (by decide) leaf2 (by push_cast; linarith only [h1]) (by push_cast; linarith only [h2])
          · by_cases h3 : x * 4 < 29
            · exact positive_interval 28 29 4 (by decide) leaf3 (by push_cast; linarith only [h2]) (by push_cast; linarith only [h3])
            · exact positive_interval 29 30 4 (by decide) leaf4 (by push_cast; linarith only [h3]) (by push_cast; linarith only [h4])
        · by_cases h6 : x * 2 < 17
          · by_cases h5 : x * 2 < 16
            · exact positive_interval 15 16 2 (by decide) leaf5 (by push_cast; linarith only [h4]) (by push_cast; linarith only [h5])
            · exact positive_interval 16 17 2 (by decide) leaf6 (by push_cast; linarith only [h5]) (by push_cast; linarith only [h6])
          · by_cases h7 : x * 2 < 18
            · exact positive_interval 17 18 2 (by decide) leaf7 (by push_cast; linarith only [h6]) (by push_cast; linarith only [h7])
            · exact positive_interval 18 19 2 (by decide) leaf8 (by push_cast; linarith only [h7]) (by push_cast; linarith only [h8])
      · by_cases h12 : x * 1 < 12
        · by_cases h10 : x * 2 < 21
          · by_cases h9 : x * 2 < 20
            · exact positive_interval 19 20 2 (by decide) leaf9 (by push_cast; linarith only [h8]) (by push_cast; linarith only [h9])
            · exact positive_interval 20 21 2 (by decide) leaf10 (by push_cast; linarith only [h9]) (by push_cast; linarith only [h10])
          · by_cases h11 : x * 2 < 22
            · exact positive_interval 21 22 2 (by decide) leaf11 (by push_cast; linarith only [h10]) (by push_cast; linarith only [h11])
            · exact positive_interval 11 12 1 (by decide) leaf12 (by push_cast; linarith only [h11]) (by push_cast; linarith only [h12])
        · by_cases h14 : x * 4 < 50
          · by_cases h13 : x * 4 < 49
            · exact positive_interval 48 49 4 (by decide) leaf13 (by push_cast; linarith only [h12]) (by push_cast; linarith only [h13])
            · exact positive_interval 49 50 4 (by decide) leaf14 (by push_cast; linarith only [h13]) (by push_cast; linarith only [h14])
          · by_cases h15 : x * 2 < 26
            · exact positive_interval 25 26 2 (by decide) leaf15 (by push_cast; linarith only [h14]) (by push_cast; linarith only [h15])
            · exact positive_interval 13 14 1 (by decide) leaf16 (by push_cast; linarith only [h15]) (by push_cast; linarith only [h16])
    · by_cases h24 : x * 1 < 26
      · by_cases h20 : x * 1 < 22
        · by_cases h18 : x * 1 < 20
          · by_cases h17 : x * 1 < 16
            · exact positive_interval 14 16 1 (by decide) leaf17 (by push_cast; linarith only [h16]) (by push_cast; linarith only [h17])
            · exact positive_interval 16 20 1 (by decide) leaf18 (by push_cast; linarith only [h17]) (by push_cast; linarith only [h18])
          · by_cases h19 : x * 1 < 21
            · exact positive_interval 20 21 1 (by decide) leaf19 (by push_cast; linarith only [h18]) (by push_cast; linarith only [h19])
            · exact positive_interval 21 22 1 (by decide) leaf20 (by push_cast; linarith only [h19]) (by push_cast; linarith only [h20])
        · by_cases h22 : x * 1 < 24
          · by_cases h21 : x * 1 < 23
            · exact positive_interval 22 23 1 (by decide) leaf21 (by push_cast; linarith only [h20]) (by push_cast; linarith only [h21])
            · exact positive_interval 23 24 1 (by decide) leaf22 (by push_cast; linarith only [h21]) (by push_cast; linarith only [h22])
          · by_cases h23 : x * 1 < 25
            · exact positive_interval 24 25 1 (by decide) leaf23 (by push_cast; linarith only [h22]) (by push_cast; linarith only [h23])
            · exact positive_interval 25 26 1 (by decide) leaf24 (by push_cast; linarith only [h23]) (by push_cast; linarith only [h24])
      · by_cases h28 : x * 1 < 36
        · by_cases h26 : x * 1 < 30
          · by_cases h25 : x * 1 < 28
            · exact positive_interval 26 28 1 (by decide) leaf25 (by push_cast; linarith only [h24]) (by push_cast; linarith only [h25])
            · exact positive_interval 28 30 1 (by decide) leaf26 (by push_cast; linarith only [h25]) (by push_cast; linarith only [h26])
          · by_cases h27 : x * 1 < 32
            · exact positive_interval 30 32 1 (by decide) leaf27 (by push_cast; linarith only [h26]) (by push_cast; linarith only [h27])
            · exact positive_interval 32 36 1 (by decide) leaf28 (by push_cast; linarith only [h27]) (by push_cast; linarith only [h28])
        · by_cases h30 : x * 1 < 38
          · by_cases h29 : x * 1 < 37
            · exact positive_interval 36 37 1 (by decide) leaf29 (by push_cast; linarith only [h28]) (by push_cast; linarith only [h29])
            · exact positive_interval 37 38 1 (by decide) leaf30 (by push_cast; linarith only [h29]) (by push_cast; linarith only [h30])
          · by_cases h31 : x * 1 < 40
            · exact positive_interval 38 40 1 (by decide) leaf31 (by push_cast; linarith only [h30]) (by push_cast; linarith only [h31])
            · exact positive_interval 40 42 1 (by decide) leaf32 (by push_cast; linarith only [h31]) (by push_cast; linarith only [h32])
  · by_cases h48 : x * 1 < 80
    · by_cases h40 : x * 2 < 100
      · by_cases h36 : x * 1 < 46
        · by_cases h34 : x * 1 < 44
          · by_cases h33 : x * 1 < 43
            · exact positive_interval 42 43 1 (by decide) leaf33 (by push_cast; linarith only [h32]) (by push_cast; linarith only [h33])
            · exact positive_interval 43 44 1 (by decide) leaf34 (by push_cast; linarith only [h33]) (by push_cast; linarith only [h34])
          · by_cases h35 : x * 1 < 45
            · exact positive_interval 44 45 1 (by decide) leaf35 (by push_cast; linarith only [h34]) (by push_cast; linarith only [h35])
            · exact positive_interval 45 46 1 (by decide) leaf36 (by push_cast; linarith only [h35]) (by push_cast; linarith only [h36])
        · by_cases h38 : x * 1 < 49
          · by_cases h37 : x * 1 < 48
            · exact positive_interval 46 48 1 (by decide) leaf37 (by push_cast; linarith only [h36]) (by push_cast; linarith only [h37])
            · exact positive_interval 48 49 1 (by decide) leaf38 (by push_cast; linarith only [h37]) (by push_cast; linarith only [h38])
          · by_cases h39 : x * 2 < 99
            · exact positive_interval 98 99 2 (by decide) leaf39 (by push_cast; linarith only [h38]) (by push_cast; linarith only [h39])
            · exact positive_interval 99 100 2 (by decide) leaf40 (by push_cast; linarith only [h39]) (by push_cast; linarith only [h40])
      · by_cases h44 : x * 1 < 64
        · by_cases h42 : x * 1 < 56
          · by_cases h41 : x * 1 < 52
            · exact positive_interval 50 52 1 (by decide) leaf41 (by push_cast; linarith only [h40]) (by push_cast; linarith only [h41])
            · exact positive_interval 52 56 1 (by decide) leaf42 (by push_cast; linarith only [h41]) (by push_cast; linarith only [h42])
          · by_cases h43 : x * 1 < 60
            · exact positive_interval 56 60 1 (by decide) leaf43 (by push_cast; linarith only [h42]) (by push_cast; linarith only [h43])
            · exact positive_interval 60 64 1 (by decide) leaf44 (by push_cast; linarith only [h43]) (by push_cast; linarith only [h44])
        · by_cases h46 : x * 1 < 72
          · by_cases h45 : x * 1 < 68
            · exact positive_interval 64 68 1 (by decide) leaf45 (by push_cast; linarith only [h44]) (by push_cast; linarith only [h45])
            · exact positive_interval 68 72 1 (by decide) leaf46 (by push_cast; linarith only [h45]) (by push_cast; linarith only [h46])
          · by_cases h47 : x * 1 < 76
            · exact positive_interval 72 76 1 (by decide) leaf47 (by push_cast; linarith only [h46]) (by push_cast; linarith only [h47])
            · exact positive_interval 76 80 1 (by decide) leaf48 (by push_cast; linarith only [h47]) (by push_cast; linarith only [h48])
    · by_cases h56 : x * 1 < 108
      · by_cases h52 : x * 1 < 96
        · by_cases h50 : x * 1 < 90
          · by_cases h49 : x * 1 < 88
            · exact positive_interval 80 88 1 (by decide) leaf49 (by push_cast; linarith only [h48]) (by push_cast; linarith only [h49])
            · exact positive_interval 88 90 1 (by decide) leaf50 (by push_cast; linarith only [h49]) (by push_cast; linarith only [h50])
          · by_cases h51 : x * 1 < 92
            · exact positive_interval 90 92 1 (by decide) leaf51 (by push_cast; linarith only [h50]) (by push_cast; linarith only [h51])
            · exact positive_interval 92 96 1 (by decide) leaf52 (by push_cast; linarith only [h51]) (by push_cast; linarith only [h52])
        · by_cases h54 : x * 1 < 102
          · by_cases h53 : x * 1 < 100
            · exact positive_interval 96 100 1 (by decide) leaf53 (by push_cast; linarith only [h52]) (by push_cast; linarith only [h53])
            · exact positive_interval 100 102 1 (by decide) leaf54 (by push_cast; linarith only [h53]) (by push_cast; linarith only [h54])
          · by_cases h55 : x * 1 < 104
            · exact positive_interval 102 104 1 (by decide) leaf55 (by push_cast; linarith only [h54]) (by push_cast; linarith only [h55])
            · exact positive_interval 104 108 1 (by decide) leaf56 (by push_cast; linarith only [h55]) (by push_cast; linarith only [h56])
      · by_cases h60 : x * 1 < 192
        · by_cases h58 : x * 1 < 128
          · by_cases h57 : x * 1 < 112
            · exact positive_interval 108 112 1 (by decide) leaf57 (by push_cast; linarith only [h56]) (by push_cast; linarith only [h57])
            · exact positive_interval 112 128 1 (by decide) leaf58 (by push_cast; linarith only [h57]) (by push_cast; linarith only [h58])
          · by_cases h59 : x * 1 < 160
            · exact positive_interval 128 160 1 (by decide) leaf59 (by push_cast; linarith only [h58]) (by push_cast; linarith only [h59])
            · exact positive_interval 160 192 1 (by decide) leaf60 (by push_cast; linarith only [h59]) (by push_cast; linarith only [h60])
        · by_cases h62 : x * 1 < 512
          · by_cases h61 : x * 1 < 256
            · exact positive_interval 192 256 1 (by decide) leaf61 (by push_cast; linarith only [h60]) (by push_cast; linarith only [h61])
            · exact positive_interval 256 512 1 (by decide) leaf62 (by push_cast; linarith only [h61]) (by push_cast; linarith only [h62])
          · by_cases h63 : x * 1 < 1024
            · exact positive_interval 512 1024 1 (by decide) leaf63 (by push_cast; linarith only [h62]) (by push_cast; linarith only [h63])
            · exact positive_tail 1024 tailCert (by push_cast; linarith only [h63])

end W10CGL
